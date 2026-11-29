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
        if let Fact::Mul(id) = term {
            let (a, b) = crate::facts::mul_of(id);
            return app2("mul", self.variable(a, depth), self.variable(b, depth));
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
        .filter(|term| !matches!(term, Fact::Rem(_) | Fact::Mul(_)))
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

/// The kernel globals of `std.integers` in one kernel, by their source name
/// (`Pos` and `NegSucc` are the constructors). The standalone prelude uses
/// the plain names; a program's kernel may qualify one when a declaration of
/// its own shares the name, so the checker looks them up by module.
#[derive(Debug, Clone)]
pub(crate) struct Globals(std::collections::BTreeMap<&'static str, String>);

impl Globals {
    /// Every name the statements and lemma readers use.
    pub(crate) const NAMES: [&'static str; 18] = [
        "Integer", "Pos", "NegSucc", "Le", "Lt", "Ne", "add", "sub", "neg", "succ", "pred",
        "scale", "mul", "rem", "And", "Or", "True", "False",
    ];
    /// The globals `lookup` finds, or `None` when one is missing.
    pub(crate) fn find(lookup: impl Fn(&str) -> Option<String>) -> Option<Self> {
        Self::NAMES
            .iter()
            .map(|name| Some((*name, lookup(name)?)))
            .collect::<Option<_>>()
            .map(Globals)
    }
    /// The names in the standalone prelude kernel.
    pub(crate) fn plain() -> Self {
        Self::find(|name| {
            Some(match name {
                "Pos" => "Integer::Pos".to_owned(),
                "NegSucc" => "Integer::NegSucc".to_owned(),
                other => other.to_owned(),
            })
        })
        .expect("every name")
    }
    pub(crate) fn get(&self, name: &str) -> &str {
        &self.0[name]
    }
    pub(crate) fn global(&self, name: &str) -> Term {
        Term::global(self.get(name))
    }
}

/// A proposition term as a kernel term and as Kush type syntax.
struct Written {
    term: Term,
    text: String,
}

fn written_integer(globals: &Globals, value: i128) -> Written {
    let (constructor, payload) = if value >= 0 {
        ("Pos", value as u128)
    } else {
        ("NegSucc", (-(value + 1)) as u128)
    };
    Written {
        term: Term::app(globals.global(constructor), natural(payload)),
        text: format!("Integer.{constructor}<{payload}>"),
    }
}

fn written_app(globals: &Globals, function: &str, left: Written, right: Written) -> Written {
    Written {
        text: format!("{function}<{}, {}>", left.text, right.text),
        term: Term::app(Term::app(globals.global(function), left.term), right.term),
    }
}

/// The statement a lemma cited for `proposition` must have (PROOF-LEMMAS):
///
/// ```text
/// Π (one binder per parameter it mentions, in order). formula
/// ```
///
/// - A parameter is an `Integer`, a `Bool` parameter used as an atom is a
///   `Bool`, and the length of a buffer parameter `xs` is an `Integer`
///   `len_xs` in its place.
/// - Each atom is written as it reads: `l <= r` is `Le<l, r>`, `l < r` is
///   `Lt<l, r>`, `l >= r` is `Le<r, l>`, `l > r` is `Lt<r, l>`, `l == r` is
///   `Eq<Integer, l, r>`, `l != r` is `Ne<l, r>`, and a Bool atom `b` (`!b`)
///   is `Eq<Bool, b, true>` (`false`).
/// - A side is the sum of its terms in order: `x`, `mul<x, y>`,
///   `rem<x, Integer.Pos<k>>`, or `scale<c, ..>` for a coefficient other than
///   one, then `add<.., c>` for a constant.
/// - Conjunctions are `And` and disjunctions `Or`.
///
/// Also returns that type as Kush source, `total fn lemma(x: Integer, ..) -> T`.
pub(crate) fn lemma_statement(
    proposition: &crate::facts::Proposition,
    globals: &Globals,
) -> Result<(Term, String), String> {
    use crate::facts::{ParamLinear, ParamTerm};
    use crate::lexer::Kind;
    // A binder is a parameter (kind 0) or its length (kind 1).
    let mut binders = std::collections::BTreeSet::new();
    for (left, _, right) in proposition.disjuncts.iter().flatten() {
        for term in left.coefficients.keys().chain(right.coefficients.keys()) {
            match *term {
                ParamTerm::Zero => {}
                ParamTerm::Param(i) | ParamTerm::Rem(i, _) => {
                    binders.insert((i, 0));
                }
                ParamTerm::Product(i, j) => {
                    binders.insert((i, 0));
                    binders.insert((j, 0));
                }
                ParamTerm::Len(i) => {
                    binders.insert((i, 1));
                }
            }
        }
    }
    let binders = binders.into_iter().collect::<Vec<_>>();
    let name = |(index, kind): (usize, u8)| {
        let base = proposition
            .names
            .get(index)
            .cloned()
            .unwrap_or_else(|| format!("x{index}"));
        if kind == 1 {
            format!("len_{base}")
        } else {
            base
        }
    };
    let boolean = |key: (usize, u8)| key.1 == 0 && proposition.booleans.contains(&key.0);
    let depth = binders.len();
    let variable = |key: (usize, u8)| Written {
        term: Term::Var(depth - 1 - binders.binary_search(&key).expect("bound parameter")),
        text: name(key),
    };
    let side = |linear: &ParamLinear| -> Written {
        let mut sum: Option<Written> = None;
        for (&term, &coefficient) in &linear.coefficients {
            let base = match term {
                ParamTerm::Param(i) => variable((i, 0)),
                ParamTerm::Len(i) => variable((i, 1)),
                ParamTerm::Product(i, j) => {
                    written_app(globals, "mul", variable((i, 0)), variable((j, 0)))
                }
                ParamTerm::Rem(i, k) => written_app(
                    globals,
                    "rem",
                    variable((i, 0)),
                    written_integer(globals, k),
                ),
                ParamTerm::Zero => continue,
            };
            if coefficient == 0 {
                continue;
            }
            let scaled = if coefficient == 1 {
                base
            } else {
                written_app(
                    globals,
                    "scale",
                    written_integer(globals, coefficient),
                    base,
                )
            };
            sum = Some(match sum {
                None => scaled,
                Some(sum) => written_app(globals, "add", sum, scaled),
            });
        }
        match sum {
            None => written_integer(globals, linear.constant),
            Some(sum) if linear.constant == 0 => sum,
            Some(sum) => written_app(
                globals,
                "add",
                sum,
                written_integer(globals, linear.constant),
            ),
        }
    };
    let atom = |left: &ParamLinear, op: &Kind, right: &ParamLinear| -> Written {
        // A Bool atom is `b == 1` or `b == 0`.
        if let (Some((&ParamTerm::Param(b), &1)), true, true) = (
            left.coefficients.iter().next(),
            left.coefficients.len() == 1 && left.constant == 0 && *op == Kind::EqEq,
            right.coefficients.is_empty(),
        ) && boolean((b, 0))
        {
            let truth = right.constant != 0;
            let b = variable((b, 0));
            return Written {
                text: format!("Eq<Bool, {}, {truth}>", b.text),
                term: Term::eq(Term::bool_type(), b.term, Term::boolean(truth)),
            };
        }
        let (left, right) = (side(left), side(right));
        match op {
            Kind::Le => written_app(globals, "Le", left, right),
            Kind::Lt => written_app(globals, "Lt", left, right),
            Kind::Ge => written_app(globals, "Le", right, left),
            Kind::Gt => written_app(globals, "Lt", right, left),
            Kind::Ne => written_app(globals, "Ne", left, right),
            _ => Written {
                text: format!("Eq<Integer, {}, {}>", left.text, right.text),
                term: Term::eq(globals.global("Integer"), left.term, right.term),
            },
        }
    };
    let fold = |items: Vec<Written>, connective: &str, unit: &str| -> Written {
        let mut items = items.into_iter().rev();
        let Some(last) = items.next() else {
            return Written {
                term: globals.global(unit),
                text: unit.to_owned(),
            };
        };
        items.fold(last, |rest, item| {
            written_app(globals, connective, item, rest)
        })
    };
    let mut disjuncts = Vec::new();
    for conjunction in &proposition.disjuncts {
        let atoms = conjunction
            .iter()
            .map(|(left, op, right)| atom(left, op, right))
            .collect::<Vec<_>>();
        disjuncts.push(fold(atoms, "And", "True"));
    }
    let body = fold(disjuncts, "Or", "False");
    let mut term = body.term;
    for key in binders.iter().rev() {
        let ty = if boolean(*key) {
            Term::bool_type()
        } else {
            globals.global("Integer")
        };
        term = Term::pi(ty, term);
    }
    let written = binders
        .iter()
        .map(|&key| {
            let ty = if boolean(key) { "Bool" } else { "Integer" };
            format!("{}: {ty}", name(key))
        })
        .collect::<Vec<_>>()
        .join(", ");
    Ok((
        term,
        format!("total fn lemma({written}) -> {} ! {{}}", body.text),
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
