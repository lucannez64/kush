//! Refinement obligations as kernel statements (PROOF-REFINE-KERNEL,
//! docs/proof-systems.md, option P-A stage 2b).
//!
//! A certificate proves `hypotheses ⊢ goal` about machine integers. Its kernel
//! statement is
//!
//! ```text
//! Π (x1 .. xk : Integer). ranges → hypotheses → clauses → goal
//! ```
//!
//! over the integers of `examples/integers.kush`:
//!
//! - one `Integer` per term (a local at a version, a length, a path);
//! - each term's machine range as two `Le` hypotheses;
//! - a constraint `Σ c·x <= b` as `Le<add(scale(c, x), ..), b>`;
//! - a disjunctive clause or goal as `Or`, `And`, `True` and `False` data.
//!
//! The kernel only checks that each statement is a type. Checking the
//! certificate as a proof of it is FND-PROOF-TRUST.
use crate::facts::{Certificate, Constraint, Dnf, Term as Fact};
use crate::kernel::{Sort, Term};

/// The connectives, as ordinary logical data next to the integers.
const CONNECTIVES: &str = "
total enum True { Yes }
total enum False {}
total enum Or<A: Type, B: Type> { Left(A), Right(B) }
total enum And<A: Type, B: Type> { Both(A, B) }
";

/// The logical source the statements are checked against: the integers
/// example without its executable `main`, and the connectives.
pub(crate) fn prelude() -> String {
    let integers = include_str!("../../../examples/integers.kush")
        .lines()
        .filter(|line| !line.starts_with("fn main("))
        .collect::<Vec<_>>()
        .join("\n");
    format!("{integers}\n{CONNECTIVES}")
}

enum Formula {
    Atom(Constraint),
    All(Vec<Formula>),
    Any(Vec<Formula>),
}

fn dnf(formula: &Dnf) -> Formula {
    Formula::Any(
        formula
            .iter()
            .map(|conjunction| {
                Formula::All(conjunction.iter().cloned().map(Formula::Atom).collect())
            })
            .collect(),
    )
}

fn app2(function: &str, left: Term, right: Term) -> Term {
    Term::app(Term::app(Term::global(function), left), right)
}

fn natural(value: u128) -> Term {
    Term::natural(value.to_string().parse().expect("decimal digits"))
}

/// An integer constant: `Pos(n)` is n and `NegSucc(n)` is -(n + 1).
fn integer(value: i128) -> Term {
    if value >= 0 {
        Term::app(Term::global("Integer::Pos"), natural(value as u128))
    } else {
        Term::app(
            Term::global("Integer::NegSucc"),
            natural((-(value + 1)) as u128),
        )
    }
}

struct Statement<'a> {
    /// The terms, in binder order: the first is the outermost `Π`.
    terms: &'a [Fact],
}

impl Statement<'_> {
    /// The variable of `term` under `depth` enclosing binders.
    fn variable(&self, term: Fact, depth: usize) -> Term {
        let index = self.terms.binary_search(&term).expect("bound term");
        Term::Var(depth - 1 - index)
    }
    fn linear(&self, constraint: &Constraint, depth: usize) -> Term {
        let mut sum: Option<Term> = None;
        for (&term, &coefficient) in &constraint.coefficients {
            if coefficient == 0 || term == Fact::Zero {
                continue;
            }
            let variable = self.variable(term, depth);
            let scaled = if coefficient == 1 {
                variable
            } else {
                app2("scale", integer(coefficient), variable)
            };
            sum = Some(match sum {
                None => scaled,
                Some(sum) => app2("add", sum, scaled),
            });
        }
        sum.unwrap_or_else(|| integer(0))
    }
    fn render(&self, formula: &Formula, depth: usize) -> Term {
        let fold = |items: &[Formula], connective: &str, unit: &str| {
            let mut items = items.iter().rev();
            let Some(last) = items.next() else {
                return Term::global(unit);
            };
            items.fold(self.render(last, depth), |rest, item| {
                app2(connective, self.render(item, depth), rest)
            })
        };
        match formula {
            Formula::Atom(constraint) => app2(
                "Le",
                self.linear(constraint, depth),
                integer(constraint.bound),
            ),
            Formula::All(items) => fold(items, "And", "True"),
            Formula::Any(items) => fold(items, "Or", "False"),
        }
    }
}

impl Certificate {
    /// The kernel statement this certificate proves (see the module comment).
    pub fn kernel_statement(&self) -> Term {
        statement(self)
    }
}

/// The kernel statement of one certificate (see the module comment).
pub(crate) fn statement(certificate: &Certificate) -> Term {
    let terms = certificate.terms().into_iter().collect::<Vec<_>>();
    let mut antecedents = Vec::new();
    for &(term, low, high) in &certificate.ranges {
        // low <= x as -x <= -low, and x <= high.
        antecedents.push(Formula::Atom(Constraint {
            coefficients: [(term, -1)].into(),
            bound: -low,
        }));
        antecedents.push(Formula::Atom(Constraint {
            coefficients: [(term, 1)].into(),
            bound: high,
        }));
    }
    antecedents.extend(certificate.hypotheses.iter().cloned().map(Formula::Atom));
    antecedents.extend(certificate.clauses.iter().map(dnf));
    let goal = match &certificate.goal_formula {
        Some(formula) => dnf(formula),
        None => Formula::Atom(certificate.goal.clone()),
    };
    let statement = Statement { terms: &terms };
    let depth = terms.len() + antecedents.len();
    let mut body = statement.render(&goal, depth);
    for (index, antecedent) in antecedents.iter().enumerate().rev() {
        body = Term::pi(statement.render(antecedent, terms.len() + index), body);
    }
    for _ in &terms {
        body = Term::pi(Term::global("Integer"), body);
    }
    body
}

/// Translate every certificate and check, in one kernel, that each
/// statement is a type of `Type<0>`. Returns how many were checked, or the
/// obligation that failed and why.
pub fn check_statements(certificates: &[Certificate]) -> Result<usize, String> {
    let statements = certificates
        .iter()
        .map(|certificate| (certificate.obligation.clone(), statement(certificate)))
        .collect::<Vec<_>>();
    crate::kernel::on_kernel_stack(move || {
        let module = crate::check::check(&prelude())
            .map_err(|error| format!("the integer prelude does not check: {}", error.message))?;
        for (obligation, statement) in &statements {
            match module.kernel.sort_closed(statement) {
                Ok(Sort::Type(level)) if level.as_constant() == Some(0) => {}
                Ok(sort) => {
                    return Err(format!(
                        "the kernel statement of '{obligation}' has sort {sort:?}, not Type<0>"
                    ));
                }
                Err(error) => {
                    return Err(format!(
                        "the kernel statement of '{obligation}' does not check: {}",
                        error.0
                    ));
                }
            }
        }
        Ok(statements.len())
    })
}
