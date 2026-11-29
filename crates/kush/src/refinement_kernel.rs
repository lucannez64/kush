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
//! over the integers of `std.integers`:
//!
//! - one `Integer` per term (a local at a version, a length, a path), and a
//!   remainder `x % k` as `rem(x, k)` over its base;
//! - each term's machine range as two `Le` hypotheses (for a remainder,
//!   `-(k-1) ..= k-1`);
//! - a constraint `Σ c·x <= b` as `Le<add(scale(c, x), ..), b>`;
//! - a disjunctive clause or goal as `Or`, `And`, `True` and `False` data.
//!
//! The kernel only checks that each statement is a type. Checking the
//! certificate as a proof of it is FND-PROOF-TRUST.
use crate::facts::{Certificate, Constraint, Dnf, Term as Fact};
use crate::kernel::{Sort, Term};

/// The logical source the statements are checked against: `std.integers`,
/// which also declares the connectives and products.
pub(crate) fn prelude() -> &'static str {
    include_str!("../std/integers.kush")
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
    /// The variable of `term`, or for a remainder, `rem(base, k)`.
    fn variable(&self, term: Fact, depth: usize) -> Term {
        if let Fact::Rem(id) = term {
            let (base, k) = crate::facts::rem_of(id);
            return app2("rem", self.variable(base, depth), integer(k));
        }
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
    // A remainder is a compound term over its base, not a binder.
    let terms = certificate
        .terms()
        .into_iter()
        .filter(|term| !matches!(term, Fact::Rem(_)))
        .collect::<Vec<_>>();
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

/// A proposition term as a kernel term and as Kush type syntax.
struct Written {
    term: Term,
    text: String,
}

fn written_integer(value: i128) -> Written {
    Written {
        term: integer(value),
        text: if value >= 0 {
            format!("Integer.Pos<{value}>")
        } else {
            format!("Integer.NegSucc<{}>", -(value + 1))
        },
    }
}

fn written_app(function: &str, left: Written, right: Written) -> Written {
    Written {
        text: format!("{function}<{}, {}>", left.text, right.text),
        term: app2(function, left.term, right.term),
    }
}

/// The statement a lemma cited for `proposition` must have (PROOF-LEMMAS):
///
/// ```text
/// Π (x_i : Integer for each parameter it mentions, in order). formula
/// ```
///
/// where each atom is written as it reads: `l <= r` is `Le<l, r>`, `l < r`
/// is `Lt<l, r>`, `l >= r` is `Le<r, l>`, `l > r` is `Lt<r, l>` and `l == r`
/// is `Eq<Integer, l, r>`. A side is the sum of its terms in order, `x`, `mul<x, y>`,
/// or `scale<c, ..>` for a coefficient other than one, then `add<.., c>` for
/// a constant. Conjunctions are `And` and disjunctions `Or`. Also returns that
/// type as Kush source, `total fn lemma(x: Integer, ..) -> T`.
pub(crate) fn lemma_statement(
    proposition: &crate::facts::Proposition,
) -> Result<(Term, String), String> {
    use crate::facts::{ParamLinear, ParamTerm};
    use crate::lexer::Kind;
    if !proposition.booleans.is_empty() {
        return Err("a lemma cannot be cited for a proposition with Bool atoms yet".into());
    }
    let mut parameters = std::collections::BTreeSet::new();
    for (left, _, right) in proposition.disjuncts.iter().flatten() {
        for term in left.coefficients.keys().chain(right.coefficients.keys()) {
            match *term {
                ParamTerm::Zero => {}
                ParamTerm::Param(i) => {
                    parameters.insert(i);
                }
                ParamTerm::Rem(i, _) => {
                    parameters.insert(i);
                }
                ParamTerm::Product(i, j) => {
                    parameters.insert(i);
                    parameters.insert(j);
                }
                ParamTerm::Len(_) => {
                    return Err(
                        "a lemma cannot be cited for a proposition about a length yet".into(),
                    );
                }
            }
        }
    }
    let parameters = parameters.into_iter().collect::<Vec<_>>();
    let name = |index: usize| {
        proposition
            .names
            .get(index)
            .cloned()
            .unwrap_or_else(|| format!("x{index}"))
    };
    let depth = parameters.len();
    let variable = |index: usize| Written {
        term: Term::Var(depth - 1 - parameters.binary_search(&index).expect("bound parameter")),
        text: name(index),
    };
    let side = |linear: &ParamLinear| -> Written {
        let mut sum: Option<Written> = None;
        for (&term, &coefficient) in &linear.coefficients {
            let base = match term {
                ParamTerm::Param(i) => variable(i),
                ParamTerm::Product(i, j) => written_app("mul", variable(i), variable(j)),
                ParamTerm::Rem(i, k) => written_app("rem", variable(i), written_integer(k)),
                ParamTerm::Zero | ParamTerm::Len(_) => continue,
            };
            if coefficient == 0 {
                continue;
            }
            let scaled = if coefficient == 1 {
                base
            } else {
                written_app("scale", written_integer(coefficient), base)
            };
            sum = Some(match sum {
                None => scaled,
                Some(sum) => written_app("add", sum, scaled),
            });
        }
        match sum {
            None => written_integer(linear.constant),
            Some(sum) if linear.constant == 0 => sum,
            Some(sum) => written_app("add", sum, written_integer(linear.constant)),
        }
    };
    let atom = |left: &ParamLinear, op: &Kind, right: &ParamLinear| -> Result<Written, String> {
        let (left, right) = (side(left), side(right));
        Ok(match op {
            Kind::Le => written_app("Le", left, right),
            Kind::Lt => written_app("Lt", left, right),
            Kind::Ge => written_app("Le", right, left),
            Kind::Gt => written_app("Lt", right, left),
            Kind::EqEq => Written {
                text: format!("Eq<Integer, {}, {}>", left.text, right.text),
                term: Term::eq(Term::global("Integer"), left.term, right.term),
            },
            _ => return Err("a lemma cannot be cited for a proposition with '!=' yet".into()),
        })
    };
    let fold = |items: Vec<Written>, connective: &str, unit: &str| -> Written {
        let mut items = items.into_iter().rev();
        let Some(last) = items.next() else {
            return Written {
                term: Term::global(unit),
                text: unit.to_owned(),
            };
        };
        items.fold(last, |rest, item| written_app(connective, item, rest))
    };
    let mut disjuncts = Vec::new();
    for conjunction in &proposition.disjuncts {
        let atoms = conjunction
            .iter()
            .map(|(left, op, right)| atom(left, op, right))
            .collect::<Result<Vec<_>, _>>()?;
        disjuncts.push(fold(atoms, "And", "True"));
    }
    let body = fold(disjuncts, "Or", "False");
    let mut term = body.term;
    for _ in &parameters {
        term = Term::pi(Term::global("Integer"), term);
    }
    let binders = parameters
        .iter()
        .map(|&index| format!("{}: Integer", name(index)))
        .collect::<Vec<_>>()
        .join(", ");
    Ok((
        term,
        format!("total fn lemma({binders}) -> {} ! {{}}", body.text),
    ))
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
        let module = crate::check::check(prelude())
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
