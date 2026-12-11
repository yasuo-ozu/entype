//! The generated crates of `generic`: generic functions with bounds on
//! `NatAdd` and `NatMul`, and calls of such a function.
//!
//! Each case has a crate of items and a control crate. The items are generic
//! functions, or calls of one generic function:
//!
//! - `natadd`: `fn g<N: NatAdd<M>, M: Nat>() {}`.
//! - `natadd_natmul`: `fn g<N: NatAdd<M> + NatMul<M>, M: Nat>() {}`.
//! - `chain`: `fn g<A: NatAdd<B>, B: Nat, C: Nat>() where Sum<A, B>:
//!   NatAdd<C> {}`.
//! - `equation`: `fn g<A: Nat, B: NatAdd<C, Output = A>, C: Nat>() {}`.
//! - `body`: `fn g<N: NatAdd<M>, M: Nat>(n: N, m: M) -> usize { (n +
//!   m).value() }`.
//! - `call_static`: `need::<A, B>()` with static numbers of 32 bits, where
//!   `fn need<A: NatAdd<B>, B: Nat>() {}`.
//! - `call_labeled`: the same, with two labels of one context.
//!
//! The control of a function has the same parameters with `Nat` bounds only,
//! and for `body` adds `n.value() + m.value()` instead. The control of calls
//! names the same types with `mention::<(A, B)>()`, which has no bounds. So
//! the difference is what the bounds on `NatAdd` and `NatMul` cost.
//!
//! Each function names its parameters after its index, as `N7` and `M7`:
//! with the same names, every function would have the same bounds, and rustc
//! could reuse what it proved for one function in the next.

use crate::common::grid;
use crate::sources::{Rng, numeral};
use std::fmt::Write;

/// One case: a kind of generic function, or of call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Case {
    NatAdd,
    NatAddMul,
    Chain,
    Equation,
    Body,
    CallStatic,
    CallLabeled,
}

impl Case {
    pub const ALL: [Case; 7] = [
        Case::NatAdd,
        Case::NatAddMul,
        Case::Chain,
        Case::Equation,
        Case::Body,
        Case::CallStatic,
        Case::CallLabeled,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Case::NatAdd => "natadd",
            Case::NatAddMul => "natadd_natmul",
            Case::Chain => "chain",
            Case::Equation => "equation",
            Case::Body => "body",
            Case::CallStatic => "call_static",
            Case::CallLabeled => "call_labeled",
        }
    }

    fn is_call(self) -> bool {
        matches!(self, Case::CallStatic | Case::CallLabeled)
    }

    /// The items of a crate: 1000 functions, or 200 calls; 200 and 100 when
    /// quick.
    pub fn items(self) -> usize {
        match (self.is_call(), grid().quick) {
            (true, _) => grid().checks,
            (false, false) => 1000,
            (false, true) => 200,
        }
    }
}

/// How entype is built for a crate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Build {
    /// With `alloc`, as `arith` and `arith-poly` build it.
    Alloc,
    /// Without any features.
    Featureless,
}

impl Build {
    pub const ALL: [Build; 2] = [Build::Alloc, Build::Featureless];

    pub fn name(self) -> &'static str {
        match self {
            Build::Alloc => "alloc",
            Build::Featureless => "featureless",
        }
    }
}

/// The function `g{i}` of a crate of `case`, or of its control.
fn function(case: Case, i: usize, control: bool) -> String {
    match (case, control) {
        (Case::NatAdd, false) => format!("pub fn g{i}<N{i}: NatAdd<M{i}>, M{i}: Nat>() {{}}"),
        (Case::NatAddMul, false) => {
            format!("pub fn g{i}<N{i}: NatAdd<M{i}> + NatMul<M{i}>, M{i}: Nat>() {{}}")
        }
        (Case::NatAdd | Case::NatAddMul, true) => {
            format!("pub fn g{i}<N{i}: Nat, M{i}: Nat>() {{}}")
        }
        (Case::Chain, false) => format!(
            "pub fn g{i}<A{i}: NatAdd<B{i}>, B{i}: Nat, C{i}: Nat>()\n\
             where\n    Sum<A{i}, B{i}>: NatAdd<C{i}>,\n{{\n}}"
        ),
        (Case::Equation, false) => {
            format!("pub fn g{i}<A{i}: Nat, B{i}: NatAdd<C{i}, Output = A{i}>, C{i}: Nat>() {{}}")
        }
        (Case::Chain | Case::Equation, true) => {
            format!("pub fn g{i}<A{i}: Nat, B{i}: Nat, C{i}: Nat>() {{}}")
        }
        (Case::Body, false) => format!(
            "pub fn g{i}<N{i}: NatAdd<M{i}>, M{i}: Nat>(n: N{i}, m: M{i}) -> usize {{\n    \
             (n + m).value()\n}}"
        ),
        (Case::Body, true) => format!(
            "pub fn g{i}<N{i}: Nat, M{i}: Nat>(n: N{i}, m: M{i}) -> usize {{\n    \
             n.value() + m.value()\n}}"
        ),
        (Case::CallStatic | Case::CallLabeled, _) => unreachable!("not a function"),
    }
}

/// How many labels `call_labeled` uses: enough for 240 ordered pairs of two
/// different labels, so no call repeats another.
const LABELS: usize = 16;

/// The operands of the calls of `case`, `n` of them, the same for the crate
/// and its control.
fn operands(case: Case, n: usize) -> Vec<(String, String)> {
    let mut rng = Rng::new(1 << 48 | case as u64);
    match case {
        Case::CallStatic => (0..n)
            .map(|_| (numeral(rng.bits(32)), numeral(rng.bits(32))))
            .collect(),
        Case::CallLabeled => {
            let mut pairs: Vec<(usize, usize)> = (0..LABELS)
                .flat_map(|a| (0..LABELS).filter(move |&b| b != a).map(move |b| (a, b)))
                .collect();
            assert!(n <= pairs.len(), "{n} calls need more labels");
            rng.shuffle(&mut pairs);
            pairs
                .into_iter()
                .take(n)
                .map(|(a, b)| (format!("L0_{a}"), format!("L0_{b}")))
                .collect()
        }
        _ => unreachable!("not a call"),
    }
}

/// The source of the crate of `case` (`control == false`), or of its
/// control.
pub fn source(case: Case, build: Build, control: bool) -> String {
    let n = case.items();
    let kind = if control { "control" } else { "bounds" };
    let mut s = format!(
        "//! Generated by entype-bench: generic {}, {n} {}, {kind}, entype {}.\n\
         #![allow(dead_code, unused_imports)]\n\
         use entype::algebra::*;\n\
         use entype::nat::Nat;\n",
        case.name(),
        if case.is_call() { "calls" } else { "functions" },
        build.name(),
    );
    if !case.is_call() {
        for i in 0..n {
            writeln!(s, "\n{}", function(case, i, control)).unwrap();
        }
        return s;
    }
    s.push_str(
        "\n/// The function called: one bound on `NatAdd`.\n\
         fn need<A: NatAdd<B>, B: Nat>() {}\n\
         /// What the control calls instead: no bounds.\n\
         fn mention<T>() {}\n",
    );
    if case == Case::CallLabeled {
        // As in `arith-poly`: entype's own context, through the hidden path.
        s.push_str(
            "\nuse entype::nat::__private::Dynamic;\n\
             pub type Cx0 = ::entype::scope::__private::Ctx<'static, ::entype::scope::__private::RootKey>;\n",
        );
        for i in 0..LABELS {
            writeln!(s, "type L0_{i} = Dynamic<Cx0, U{i}>;").unwrap();
        }
    }
    s.push_str("\npub fn calls() {\n");
    for (a, b) in operands(case, n) {
        if control {
            writeln!(s, "    mention::<({a}, {b})>();").unwrap();
        } else {
            writeln!(s, "    need::<{a}, {b}>();").unwrap();
        }
    }
    s.push_str("}\n");
    s
}
