//! Lemmas that combine with the facts at a call (PROOF-LEMMAS-FACTS,
//! docs/proof-systems.md, option P-A stage 3).
//!
//! A cited lemma whose type is not the obligation's statement is read back
//! into linear constraints:
//!
//! ```text
//! Π (x1 .. xn : Integer). premise → .. → conclusion
//! ```
//!
//! Each premise and the conclusion is built from `std.integers`' `Le`, `Lt`,
//! `Ne`, `Eq<Integer, ..>`, `And`, `Or`, `True` and `False` over `add`, `sub`,
//! `neg`, `succ`, `pred`, `scale`, `mul`, `rem` and constants. The globals are
//! the ones `std.integers` declares, found by module, so a program's own
//! `Le` never stands in for them.
//!
//! The lemma is then instantiated on the terms the solver sees at the call.
//! A product or remainder in the lemma matches one of the solver's, and any
//! parameter left over ranges over the plain terms, within a budget. For each
//! instance whose premises the solver proves, the conclusion becomes a fact.
use crate::facts::{self, Constraint, Dnf, Term as Fact};
use crate::kernel::Term;
use crate::refinement_kernel::Globals;
use std::collections::{BTreeMap, BTreeSet};

/// Most instances tried per citation.
const MAX_INSTANCES: usize = 64;
/// Most disjuncts a lemma formula may expand to.
const MAX_DNF: usize = 32;

/// A term of a lemma over its parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Var(usize),
    Mul(usize, usize),
    Rem(usize, i128),
}

#[derive(Debug, Clone, Default)]
struct Linear {
    coefficients: BTreeMap<Atom, i128>,
    constant: i128,
}

impl Linear {
    fn constant(value: i128) -> Self {
        Linear {
            coefficients: BTreeMap::new(),
            constant: value,
        }
    }
    fn atom(atom: Atom) -> Self {
        Linear {
            coefficients: BTreeMap::from([(atom, 1)]),
            constant: 0,
        }
    }
    fn add_scaled(mut self, other: &Linear, factor: i128) -> Option<Self> {
        for (atom, coefficient) in &other.coefficients {
            let entry = self.coefficients.entry(*atom).or_insert(0);
            *entry = entry.checked_add(coefficient.checked_mul(factor)?)?;
            if *entry == 0 {
                self.coefficients.remove(atom);
            }
        }
        self.constant = self
            .constant
            .checked_add(other.constant.checked_mul(factor)?)?;
        Some(self)
    }
    fn scale(self, factor: i128) -> Option<Self> {
        Linear::default().add_scaled(&self, factor)
    }
    fn single_var(&self) -> Option<usize> {
        match self.coefficients.iter().next() {
            Some((Atom::Var(i), 1)) if self.coefficients.len() == 1 && self.constant == 0 => {
                Some(*i)
            }
            _ => None,
        }
    }
}

/// `Σ c·atom <= bound`, as in [`facts::Constraint`].
type Bound = (BTreeMap<Atom, i128>, i128);
/// A disjunction of conjunctions of bounds.
type Formula = Vec<Vec<Bound>>;

/// A lemma read back from its kernel type.
#[derive(Debug, Clone)]
pub(crate) struct Lemma {
    vars: usize,
    premises: Vec<Formula>,
    conclusion: Formula,
}

fn and(a: Formula, b: Formula) -> Result<Formula, String> {
    if a.len() * b.len() > MAX_DNF {
        return Err("the lemma's formula expands to too many cases".into());
    }
    let mut out = Vec::new();
    for left in &a {
        for right in &b {
            let mut both = left.clone();
            both.extend(right.iter().cloned());
            out.push(both);
        }
    }
    Ok(out)
}

fn or(mut a: Formula, b: Formula) -> Result<Formula, String> {
    a.extend(b);
    if a.len() > MAX_DNF {
        return Err("the lemma's formula expands to too many cases".into());
    }
    Ok(a)
}

/// `left - right + shift <= 0` as a formula.
fn at_most(left: &Linear, right: &Linear, shift: i128) -> Result<Formula, String> {
    let overflow = || "the lemma's constants overflow".to_owned();
    let difference = left.clone().add_scaled(right, -1).ok_or_else(overflow)?;
    let bound = difference
        .constant
        .checked_add(shift)
        .and_then(i128::checked_neg)
        .ok_or_else(overflow)?;
    Ok(vec![vec![(difference.coefficients, bound)]])
}

/// The head and arguments of an application.
fn spine(term: &Term) -> (&Term, Vec<&Term>) {
    let mut arguments = Vec::new();
    let mut head = term;
    while let Term::App(function, argument) = head {
        arguments.push(argument.as_ref());
        head = function;
    }
    arguments.reverse();
    (head, arguments)
}

fn natural(term: &Term) -> Option<i128> {
    match term {
        Term::Zero => Some(0),
        Term::Literal(value) => value.to_string().parse().ok(),
        Term::Succ(inner) => natural(inner)?.checked_add(1),
        _ => None,
    }
}

struct Reader<'g> {
    globals: &'g Globals,
    vars: usize,
}

impl Reader<'_> {
    fn is(&self, head: &Term, name: &str) -> bool {
        matches!(head, Term::Global(global, _) if global == self.globals.get(name))
    }
    fn unsupported(&self, what: &str) -> String {
        format!(
            "a lemma that combines with the facts must state {what} with std.integers' Le, Lt, Ne, Eq<Integer, ..>, And and Or over add, sub, neg, scale, mul, rem and constants"
        )
    }
    fn integer(&self, term: &Term, depth: usize) -> Result<Linear, String> {
        let overflow = || "the lemma's constants overflow".to_owned();
        if let Term::Var(index) = term {
            let position = depth
                .checked_sub(index + 1)
                .filter(|position| *position < self.vars)
                .ok_or_else(|| self.unsupported("integers"))?;
            return Ok(Linear::atom(Atom::Var(position)));
        }
        let (head, arguments) = spine(term);
        let unsupported = || self.unsupported("integers");
        match arguments.as_slice() {
            [value] if self.is(head, "Pos") => {
                natural(value).map(Linear::constant).ok_or_else(unsupported)
            }
            [value] if self.is(head, "NegSucc") => natural(value)
                .and_then(|n| n.checked_add(1)?.checked_neg())
                .map(Linear::constant)
                .ok_or_else(unsupported),
            [value] if self.is(head, "neg") => {
                self.integer(value, depth)?.scale(-1).ok_or_else(overflow)
            }
            [value] if self.is(head, "succ") => self
                .integer(value, depth)?
                .add_scaled(&Linear::constant(1), 1)
                .ok_or_else(overflow),
            [value] if self.is(head, "pred") => self
                .integer(value, depth)?
                .add_scaled(&Linear::constant(1), -1)
                .ok_or_else(overflow),
            [a, b] if self.is(head, "add") || self.is(head, "sub") => {
                let factor = if self.is(head, "add") { 1 } else { -1 };
                self.integer(a, depth)?
                    .add_scaled(&self.integer(b, depth)?, factor)
                    .ok_or_else(overflow)
            }
            [a, b] if self.is(head, "scale") || self.is(head, "mul") => {
                let (a, b) = (self.integer(a, depth)?, self.integer(b, depth)?);
                if a.coefficients.is_empty() {
                    return b.scale(a.constant).ok_or_else(overflow);
                }
                if b.coefficients.is_empty() {
                    return a.scale(b.constant).ok_or_else(overflow);
                }
                let (i, j) = (
                    a.single_var().ok_or_else(unsupported)?,
                    b.single_var().ok_or_else(unsupported)?,
                );
                Ok(Linear::atom(Atom::Mul(i.min(j), i.max(j))))
            }
            [a, k] if self.is(head, "rem") => {
                let k = self.integer(k, depth)?;
                let base = self.integer(a, depth)?;
                if !k.coefficients.is_empty() || k.constant <= 0 {
                    return Err(unsupported());
                }
                let i = base.single_var().ok_or_else(unsupported)?;
                Ok(Linear::atom(Atom::Rem(i, k.constant)))
            }
            _ => Err(unsupported()),
        }
    }
    fn proposition(&self, term: &Term, depth: usize) -> Result<Formula, String> {
        if let Term::Eq { ty, left, right } = term
            && self.is(ty, "Integer")
        {
            let (left, right) = (self.integer(left, depth)?, self.integer(right, depth)?);
            return and(at_most(&left, &right, 0)?, at_most(&right, &left, 0)?);
        }
        let (head, arguments) = spine(term);
        match arguments.as_slice() {
            [] if self.is(head, "True") => Ok(vec![vec![]]),
            [] if self.is(head, "False") => Ok(vec![]),
            [a, b] if self.is(head, "Le") => {
                at_most(&self.integer(a, depth)?, &self.integer(b, depth)?, 0)
            }
            [a, b] if self.is(head, "Lt") => {
                at_most(&self.integer(a, depth)?, &self.integer(b, depth)?, 1)
            }
            [a, b] if self.is(head, "Ne") => {
                let (a, b) = (self.integer(a, depth)?, self.integer(b, depth)?);
                or(at_most(&a, &b, 1)?, at_most(&b, &a, 1)?)
            }
            [a, b] if self.is(head, "And") => {
                and(self.proposition(a, depth)?, self.proposition(b, depth)?)
            }
            [a, b] if self.is(head, "Or") => {
                or(self.proposition(a, depth)?, self.proposition(b, depth)?)
            }
            _ => Err(self.unsupported("its premises and conclusion")),
        }
    }
}

/// Read a lemma's kernel type (see the module comment).
pub(crate) fn read(ty: &Term, globals: &Globals) -> Result<Lemma, String> {
    let mut reader = Reader { globals, vars: 0 };
    let mut premises = Vec::new();
    let mut depth = 0;
    let mut body = ty;
    while let Term::Pi { domain, codomain } = body {
        if premises.is_empty() && reader.is(domain, "Integer") {
            reader.vars += 1;
        } else {
            premises.push(reader.proposition(domain, depth)?);
        }
        depth += 1;
        body = codomain;
    }
    let conclusion = reader.proposition(body, depth)?;
    Ok(Lemma {
        vars: reader.vars,
        premises,
        conclusion,
    })
}

impl Lemma {
    fn formulas(&self) -> impl Iterator<Item = &Formula> {
        self.premises
            .iter()
            .chain(std::iter::once(&self.conclusion))
    }
    /// The instances of the lemma's parameters on `terms` (see the module
    /// comment), at most [`MAX_INSTANCES`].
    pub(crate) fn instances(&self, terms: &BTreeSet<Fact>) -> Vec<Vec<Fact>> {
        let mut patterns = BTreeSet::new();
        for formula in self.formulas() {
            for (coefficients, _) in formula.iter().flatten() {
                patterns.extend(
                    coefficients
                        .keys()
                        .filter(|atom| !matches!(atom, Atom::Var(_)))
                        .copied(),
                );
            }
        }
        let patterns = patterns.into_iter().collect::<Vec<_>>();
        let plain = terms
            .iter()
            .copied()
            .filter(|term| !matches!(term, Fact::Zero))
            .collect::<Vec<_>>();
        let mut out = Vec::new();
        self.anchor(
            &patterns,
            0,
            &mut vec![None; self.vars],
            terms,
            &plain,
            &mut out,
        );
        out.sort();
        out.dedup();
        out
    }
    fn anchor(
        &self,
        patterns: &[Atom],
        index: usize,
        binding: &mut Vec<Option<Fact>>,
        terms: &BTreeSet<Fact>,
        plain: &[Fact],
        out: &mut Vec<Vec<Fact>>,
    ) {
        if out.len() >= MAX_INSTANCES {
            return;
        }
        let Some(pattern) = patterns.get(index) else {
            Self::fill(0, binding, plain, out);
            return;
        };
        let bound = |binding: &[Option<Fact>], var: usize, term: Fact| {
            binding[var].is_none_or(|existing| existing == term)
        };
        for term in terms {
            let pairs = match (*pattern, *term) {
                (Atom::Mul(i, j), Fact::Mul(id)) => {
                    let (a, b) = facts::mul_of(id);
                    vec![((i, a), (j, b)), ((i, b), (j, a))]
                }
                (Atom::Rem(i, k), Fact::Rem(id)) if facts::rem_of(id).1 == k => {
                    let base = facts::rem_of(id).0;
                    vec![((i, base), (i, base))]
                }
                _ => continue,
            };
            for ((i, a), (j, b)) in pairs {
                if !bound(binding, i, a) || !bound(binding, j, b) || (i == j && a != b) {
                    continue;
                }
                let saved = binding.clone();
                binding[i] = Some(a);
                binding[j] = Some(b);
                self.anchor(patterns, index + 1, binding, terms, plain, out);
                *binding = saved;
            }
        }
    }
    /// Bind the parameters no product or remainder fixed to plain terms.
    fn fill(var: usize, binding: &mut Vec<Option<Fact>>, plain: &[Fact], out: &mut Vec<Vec<Fact>>) {
        if out.len() >= MAX_INSTANCES {
            return;
        }
        if var == binding.len() {
            out.push(binding.iter().map(|term| term.expect("bound")).collect());
            return;
        }
        if binding[var].is_some() {
            Self::fill(var + 1, binding, plain, out);
            return;
        }
        for term in plain {
            binding[var] = Some(*term);
            Self::fill(var + 1, binding, plain, out);
            binding[var] = None;
        }
    }
    /// The premises and the conclusion of one instance, over the solver's
    /// terms.
    pub(crate) fn instance(&self, binding: &[Fact]) -> (Vec<Dnf>, Dnf) {
        let term = |atom: Atom| match atom {
            Atom::Var(i) => binding[i],
            Atom::Mul(i, j) => facts::mul_term(binding[i], binding[j]),
            Atom::Rem(i, k) => facts::rem_term(binding[i], k),
        };
        let formula = |formula: &Formula| -> Dnf {
            formula
                .iter()
                .map(|conjunction| {
                    conjunction
                        .iter()
                        .map(|(coefficients, bound)| {
                            let mut mapped: BTreeMap<Fact, i128> = BTreeMap::new();
                            for (atom, coefficient) in coefficients {
                                *mapped.entry(term(*atom)).or_insert(0) += coefficient;
                            }
                            mapped.retain(|_, coefficient| *coefficient != 0);
                            Constraint {
                                coefficients: mapped,
                                bound: *bound,
                            }
                        })
                        .collect()
                })
                .collect()
        };
        (
            self.premises.iter().map(formula).collect(),
            formula(&self.conclusion),
        )
    }
}
