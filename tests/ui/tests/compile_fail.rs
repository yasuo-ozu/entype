//! Pins down `entype`' compile-time-rejection guarantees as `#[subcrate]` UI
//! cases.
//!
//! They are a package of their own, `entype-ui`, rather than one of `entype`'
//! integration tests, because subcrate needs a build script and can only reach
//! a crate that is a normal dependency of the package it runs in. Inside
//! `entype`, that would make `subcrate` and `serde_json` dependencies of every
//! crate that depends on `entype`, and run the build script in each of their
//! builds.
//!
//! Each `fail_*` module below is a real crate holding one genuine guarantee of
//! `entype`, and is expected to fail to compile with the stated error. This
//! package's build script compiles every case and checks its diagnostics, so an
//! unmet expectation fails the *build* of `entype-ui`, with the unmet
//! expectation and what rustc actually said. Their positive controls, the
//! `pass_*` cases that must compile, are in `compile_pass.rs`.
//!
//! A case checks the error code and the name of the bound it is about, not the
//! full rendered diagnostic: that is exactly what the case claims, and it does
//! not churn when rustc rephrases a note. `should_spanned` adds the code a
//! diagnostic must underline where the error code alone would be ambiguous.
//! Each case holds on rustc 1.88 and on nightly; where the two underline
//! different code, a case names what both underline, such as the whole `a[i]`
//! of an index that is refused.
//!
//! Two cases carry more weight than the rest, because they pin claims nothing
//! else can see. `fail_label_mismatch` is the whole point of a label:
//! differently named runtime numbers do not mix. `fail_distinct_products_unify`
//! is the whole point of the polynomial normal form's degree-2 indexing: `r*r`
//! and `r*c` must land in different slots. Every positive assertion about
//! degree 2 compares two expressions that walk the same machinery, so both
//! sides would move together under a bug there.
//!
//! The cases are not feature-gated, because subcrate's build helper ignores
//! `cfg` on a `#[subcrate]` module. Its nested build of `::entype` passes no
//! feature flags either, so every case sees `entype` with this package's
//! *default* features, which include `serde`, whatever the outer command's
//! flags (see `Cargo.toml`). `pass_static_deserializes`, in `compile_pass.rs`,
//! fails the build if that ever stops holding.
//!
//! One guarantee this file deliberately does *not* pin down: that `Static` is
//! sealed against downstream impls. Its E0277 diagnostic lists every type in
//! the crate that already implements the private trait that seals it, so the
//! only stable thing to check would be the error code, which says nothing about
//! why.

use subcrate::subcrate;

/// The `IsLess` marker on an equal pair: 5 is not less than 5.
#[subcrate(::entype, should_error = "E0277", should_error = "IsLess")]
mod fail_lt_not_less {
    use entype::algebra::{IsLess, NatCmp, U5};
    use entype::nat::Nat;

    fn needs_lt<A: NatCmp<B>, B: Nat>()
    where
        <A as NatCmp<B>>::Out: IsLess,
    {
    }

    pub fn f() {
        needs_lt::<U5, U5>();
    }
}

/// The `IsGreater` marker used backwards: 3 is not greater than 5.
///
/// There is no `NatGt` trait — a direction is stated as a bound on `NatCmp`'s
/// output, which is the same claim with one fewer layer of names.
#[subcrate(::entype, should_error = "E0277", should_error = "IsGreater")]
mod fail_gt_wrong_direction {
    use entype::algebra::{IsGreater, NatCmp, U3, U5};
    use entype::nat::Nat;

    fn needs_gt<A: NatCmp<B>, B: Nat>()
    where
        <A as NatCmp<B>>::Out: IsGreater,
    {
    }

    pub fn f() {
        needs_gt::<U3, U5>();
    }
}

/// `NatSub` is only implemented where `A >= B`; 0 - 1 would be negative.
#[subcrate(::entype, should_error = "E0277", should_error = "NatSub")]
mod fail_sub_negative {
    use entype::algebra::{Diff, U0, U1};
    use entype::nat::Static;

    pub fn f() {
        let _ = <Diff<U0, U1> as Static>::USIZE;
    }
}

/// `Log2` is exact: it is defined only for powers of two, so `Log2<U6>` does
/// not compile.
#[subcrate(::entype, should_error = "E0277", should_error = "power of two")]
mod fail_log2_not_a_power_of_two {
    use entype::algebra::{Log2, U6};
    use entype::nat::Nat;

    pub fn f() {
        let _ = <Log2<U6> as Nat>::STATIC;
    }
}

/// Dividing static numbers by zero does not type-check: no ceiling-division
/// impl takes a `Z` divisor. Pinned as `DivCeil<Z>` because stable and nightly
/// blame different layers of it (the divisor's `D0<Z>` and `NatDivCeil<Z>`
/// respectively); both name the obligation.
#[subcrate(::entype, should_error = "E0277", should_error = "DivCeil<Z>")]
mod fail_div_by_zero {
    use entype::algebra::{DivCeil, U0, U5};
    use entype::nat::Nat;

    pub fn f() {
        let _ = <DivCeil<U5, U0> as Nat>::STATIC;
    }
}

/// A difference of run-time numbers must be proven not to go below zero: the
/// right side must be at most the left in every term. `rows - cols` is not.
/// Pinned as "cannot subtract": recent compilers show `NatSub`'s message,
/// others report the inner `form::SubN` bound, which carries the same message.
#[subcrate(::entype, should_error = "E0277", should_error = "cannot subtract")]
mod fail_sub_not_proven {
    use entype::algebra::NatSub;
    use entype::entype;

    #[entype]
    pub fn f() {
        let rows = entype!({ 3 });
        let cols = entype!({ 2 });
        let _ = rows.nat_sub(cols);
    }
}

/// `rows - 1` may go below zero, since `rows` may be zero.
#[subcrate(::entype, should_error = "E0277", should_error = "cannot subtract")]
mod fail_sub_constant_not_proven {
    use entype::algebra::{NatSub, U1};
    use entype::entype;

    #[entype]
    pub fn f() {
        let rows = entype!({ 3 });
        let _ = rows.nat_sub(U1::default());
    }
}

/// Min and max of run-time numbers exist only where the comparison is decided;
/// `rows` and `cols` are not ordered by their types. The error is `NatMin`'s,
/// not one of its impls' bounds (`form::PickMin`), which are
/// `do_not_recommend`.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "cannot take the smaller"
)]
mod fail_min_undecided {
    use entype::algebra::NatMin;
    use entype::entype;

    #[entype]
    pub fn f() {
        let rows = entype!({ 3 });
        let cols = entype!({ 2 });
        let _ = rows.min(cols);
    }
}

/// A function passes its own label to a call of itself: the inner call's
/// context has the same key and another lifetime, so the bound the function
/// states for it does not hold, and the label would leave its context. The
/// error names the label, `K`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`K` does not live long enough",
    should_spanned = "down(k, depth - 1)",
    should_not_error = "closure"
)]
mod fail_entype_own_label_into_recursion {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(N + K)]
    pub fn down<N>(n: N, depth: usize) -> usize {
        let k = entype!(K @ depth);
        let here = n.nat_add(k).value();
        if depth == 0 {
            here
        } else {
            here + down(k, depth - 1)
        }
    }

    #[entype]
    pub fn f() -> usize {
        let n = entype!({ 1 });
        down(n, 2)
    }
}

/// A generic function that adds its own label to its caller's number needs a
/// bound that says so: without it, a number of a type parameter has no
/// `nat_add`.
#[subcrate(
    ::entype,
    should_error = "E0599",
    should_error = "no method named `nat_add` found for type parameter `N`",
    error_count = 1
)]
mod fail_entype_generic_without_bound {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    fn widen<N: Nat>(n: N, extra: usize) -> usize {
        let k = entype!(extra);
        n.nat_add(k).value()
    }

    #[entype]
    pub fn f() -> usize {
        let n = entype!({ 3 });
        widen(n, 2)
    }
}

/// The same by `+`: without the bound, a number of a type parameter has no
/// `Add` impl for the label. rustc reports it as E0369, `core::ops::Add`'s
/// own error, which suggests a bound on `Add` rather than `#[entype(N + K)]`.
#[subcrate(
    ::entype,
    should_error = "E0369",
    should_error = "to `N`",
    should_spanned = "+",
    error_count = 1
)]
mod fail_entype_generic_operator_without_bound {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    fn widen<N: Nat>(n: N, extra: usize) -> usize {
        let k = entype!(extra);
        (n + k).value()
    }

    #[entype]
    pub fn f() -> usize {
        let n = entype!({ 3 });
        widen(n, 2)
    }
}

/// With a bound for one of its labels but not for the one it adds, rustc
/// takes the one bound for what `+` wants, and reports a type mismatch
/// between the two labels' forms: it does not say which bound is missing.
#[subcrate(
    ::entype,
    should_error = "E0308",
    should_error = "mismatched types",
    should_spanned = "j",
    error_count = 1
)]
mod fail_entype_generic_with_the_bound_of_another_label {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(N + K)]
    pub fn widen<N: Nat>(n: N, x: usize, y: usize) -> usize {
        let k = entype!(K @ x);
        let j = entype!(y);
        (n + j).value() + k.value()
    }
}

/// A bound on a type parameter that holds a number still to be worked out,
/// as `Sum<U1, U2>` written by hand, fails at the item: rustc works out the
/// bound `NatAdd` implies, that the sum is a number, against the bounds as
/// written, and does not match `N: NatAdd<U3>` against `N: NatAdd<Sum<U1,
/// U2>>`. The algebra docs say to write such a number as `U3` or
/// `Nat!(1 + 2)`, which the macro works out to its digits; `tests/operators.rs`
/// has those in bounds, and `Static!(100)` too. rustc 1.88 also gives
/// `NatAdd`'s own error at the bound, and nightly does not, so the number of
/// errors is left out.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "cannot add `D3<Z>` to `N`"
)]
mod fail_bound_with_a_sum_to_work_out {
    use entype::algebra::{NatAdd, Sum, U1, U2};

    pub fn f<N: NatAdd<Sum<U1, U2>>>(_: N) {}
}

/// `Nat::from_number_unchecked` builds a number from a `usize` with no check.
/// It is `unsafe`: safe code cannot call it, so it cannot make a number, static
/// or labeled, that holds a value its type does not allow.
#[subcrate(
    ::entype,
    should_error = "E0133",
    should_error = "from_number_unchecked",
    error_count = 1
)]
mod fail_from_number_unchecked_needs_unsafe {
    use entype::nat::Nat;

    pub fn forge<S: Nat>() -> S {
        S::from_number_unchecked(5)
    }
}

/// `==` and `<` take a number on the left: a `usize` there has no impl for a
/// number, which would make `x == y.into()` ambiguous for every `usize` `x`.
#[subcrate(::entype, should_error = "E0277", should_error = "can't compare")]
mod fail_compare_usize_on_the_left {
    use entype::algebra::U5;

    pub fn f() -> bool {
        5 == U5
    }
}

/// The attribute's arguments name a label by the name its `entype!` gives it,
/// so one name names one label: a second `entype!` with it is refused.
#[subcrate(
    ::entype,
    should_error = "`K` names another label of this function already",
    should_spanned = "K",
    error_count = 1
)]
mod fail_entype_label_name_given_twice {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(N + K)]
    pub fn f<N: Nat>(n: N, x: usize) -> usize {
        let k = entype!(K @ x);
        let j = entype!(K @ x + 1);
        n.value() + k.value() + j.value()
    }
}

/// A label's name that is also a generic parameter's is refused, rather than
/// read as either.
#[subcrate(
    ::entype,
    should_error = "`K` is a generic parameter of this function, so it cannot name a label too",
    should_spanned = "K",
    error_count = 1
)]
mod fail_entype_label_name_is_a_generic_parameter {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(N + K)]
    pub fn f<N: Nat, K: Nat>(n: N, _m: K, x: usize) -> usize {
        let k = entype!(K @ x);
        n.value() + k.value()
    }
}

/// A name in the arguments that is no type parameter and that no `entype!`
/// gives: the error says how to name a label.
#[subcrate(
    ::entype,
    should_error = "`J` is neither a type parameter of this function nor the name of one of its labels",
    should_error = "`entype!(J @ v)`",
    should_spanned = "J",
    error_count = 1
)]
mod fail_entype_expression_names_no_label {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(N + J)]
    pub fn f<N: Nat>(n: N, x: usize) -> usize {
        let k = entype!(K @ x);
        n.value() + k.value()
    }
}

/// A label's name is for the attribute's arguments only: it is no type, and
/// the attribute leaves the signature as written, so a type that names it is
/// rustc's own error. (Not its code, which nightly has changed.)
#[subcrate(
    ::entype,
    should_error = "cannot find type `K` in this scope",
    should_spanned = "K",
    error_count = 1
)]
mod fail_entype_label_name_is_not_a_type {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(x: usize, _out: &mut Vec<K>) -> usize {
        let k = entype!(K @ x);
        k.value()
    }
}

/// A label's name before `@` is one identifier, and a value follows it.
#[subcrate(
    ::entype,
    should_error = "`entype!` names its label with one identifier before `@`",
    should_error = "`entype!` takes a value",
    error_count = 4
)]
mod fail_entype_label_name_malformed {
    use entype::entype;

    #[entype]
    pub fn f(x: usize) {
        let _a = entype!(@ x);
        let _b = entype!(1 @ x);
        let _c = entype!(self::C @ x);
        let _d = entype!(D @);
    }
}

/// An expression of labels alone states nothing the body does not know.
#[subcrate(
    ::entype,
    should_error = "`K + 1` names no type parameter, so it states nothing",
    should_spanned = "K + 1",
    error_count = 1
)]
mod fail_entype_expression_of_labels_alone {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(K + 1)]
    pub fn f(x: usize) -> usize {
        let k = entype!(K @ x);
        k.value()
    }
}

/// Labels of two blocks side by side never meet, so an expression that mixes
/// them is refused.
#[subcrate(
    ::entype,
    should_error = "`A` and `B` are labels of two blocks side by side",
    should_spanned = "B",
    error_count = 1
)]
mod fail_entype_expression_of_labels_apart {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(N + A, N + A + B)]
    pub fn f<N: Nat>(n: N, x: usize) -> usize {
        let a = {
            let a = entype!(A @ x);
            n.nat_add(a).value()
        };
        let b = {
            let b = entype!(B @ x);
            b.value()
        };
        a + b
    }
}

/// An expression with one of the function's own labels on the left is a bound
/// on that label's type, which rustc then uses for the label's own arithmetic
/// too: `k + j` then wants the caller's number. Expressions put the type
/// parameter on the left.
#[subcrate(
    ::entype,
    should_error = "E0308",
    should_error = "mismatched types",
    should_spanned = "j",
    error_count = 1
)]
mod fail_entype_bound_with_an_own_label_on_the_left {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Nat;

    #[entype(K + N)]
    pub fn f<N: Nat>(n: N, x: usize, y: usize) -> usize {
        let k = entype!(K @ x);
        let j = entype!(y);
        k.nat_add(n).value() + k.nat_add(j).value()
    }
}

/// The proof `if_equal` gives holds only inside the callback: it cannot leave
/// it.
#[subcrate(::entype, should_error = "lifetime may not live long enough")]
mod fail_if_equal_escape {
    use entype::entype;
    use entype::scope::if_equal;

    #[entype]
    pub fn f() {
        let a = entype!({ 2 });
        let b = entype!({ 2 });
        let _leaked = if_equal(a, b, |rw| rw);
    }
}

/// A rewrite replaces only the label it was given: an array of another label
/// keeps its length type, even when the values agree.
#[subcrate(::entype, should_error = "E0271", should_error = "COUNT")]
mod fail_if_equal_other_label {
    use entype::algebra::Z;
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, IntoFixedIterator, range};
    use entype::scope::if_equal;

    #[entype]
    pub fn f() {
        let a = entype!({ 2 });
        let b = entype!({ 2 });
        let c = entype!({ 2 });
        let x: Array<_, _> = range(Z, a).map(|i| i).collect();
        let y: Array<_, _> = range(Z, c).map(|i| i).collect();
        if_equal(a, b, |rw| {
            let _ = x.into_fixed_iter().zip_exact(rw.array(y).into_fixed_iter());
        });
    }
}

/// The label `if_equal` replaces is one label, a `entype::nat::Label`: a sum
/// of labels is not one, given to `if_equal` or to generic code bounded on
/// `Label`.
#[subcrate(
    ::entype,
    should_error = "is not one label",
    should_error = "a label is a number that `entype!` gives",
    should_spanned = "a.nat_add(a)"
)]
mod fail_label_not_one {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Label;
    use entype::scope::if_equal;

    fn one<B: Label>(_: B) {}

    #[entype]
    pub fn f(x: usize) {
        let a = entype!(x);
        one(a.nat_add(a));
        let _ = if_equal(a, a.nat_add(a), |_| ());
    }
}

/// A proof that `below` gives names its labels' context, so like the labels it
/// is about, it cannot leave the block that binds them.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`a` does not live long enough",
    should_spanned = "a"
)]
mod fail_proof_escape {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() {
        let leaked = {
            let a = entype!({ 1 });
            let b = entype!({ 2 });
            a.below(b)
        };
        let _ = leaked.map(|p| p.du());
    }
}

/// `transit` chains two proofs only through the number they share: `a < b`
/// and `c < d` say nothing about `a` and `d`.
#[subcrate(::entype, should_error = "E0308", should_error = "mismatched types")]
mod fail_transit_without_shared_number {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() {
        let a = entype!({ 1 });
        let b = entype!({ 2 });
        let c = entype!({ 3 });
        let d = entype!({ 4 });
        let ab = a.below(b).unwrap();
        let cd = c.below(d).unwrap();
        let _ = ab.transit(cd);
    }
}

/// A proof that `a <= n`, `0 <= a < n + 1`, does not show `a < n`.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in"
)]
mod fail_le_proof_is_not_below {
    use entype::algebra::U0;
    use entype::entype;
    use entype::nat::Nat;
    use entype::proof::Within;

    fn shows_below<N, P: Within<U0, N>>(_: P, _: N) {}

    #[entype]
    pub fn f() {
        let a = entype!({ 1 });
        let n = entype!({ 4 });
        shows_below(a.at_most(n).unwrap(), n);
    }
}

/// A proof that `0 <= a < n` says nothing about a lower bound above zero.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in"
)]
mod fail_lower_bound_not_shown {
    use entype::algebra::U1;
    use entype::entype;
    use entype::nat::Nat;
    use entype::proof::Within;

    fn shows_from_one<N, P: Within<U1, N>>(_: P, _: N) {}

    #[entype]
    pub fn f() {
        let a = entype!({ 1 });
        let n = entype!({ 4 });
        shows_from_one(a.below(n).unwrap(), n);
    }
}

/// `Within<LB, Inf>` still needs the lower bound: `3 >= 4` is not shown.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in"
)]
mod fail_at_least_not_shown {
    use entype::algebra::{Inf, U3, U4};
    use entype::proof::Within;

    fn at_least_four<P: Within<U4, Inf>>(_: P) {}

    pub fn f() {
        at_least_four(U3::default());
    }
}

/// A Rust array of another length does not convert.
#[subcrate(
    ::entype,
    should_error = "E0080",
    should_error = "the Rust array's length is not the `Array`'s"
)]
mod fail_from_array_of_another_length {
    use entype::algebra::U3;
    use entype::array::Array;

    pub fn f() -> Array<U3, i32> {
        [1, 2].into()
    }
}

/// A proof with no upper bound, as `at_least` gives, is no index.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in",
    should_spanned = "a[p]"
)]
mod fail_index_by_lower_bound_only {
    use entype::algebra::{U1, Z};
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, range};
    use entype::nat::Nat;

    #[entype]
    pub fn f() {
        let i = entype!({ 1 });
        let n = entype!({ 3 });
        let a: Array<_, _> = range(Z, n).collect();
        let p = i.at_least(U1::default()).unwrap();
        let _ = a[p];
    }
}

/// A `usize` side is one value, held by one proof: `a < 8` and `0 < c` say
/// nothing about `a` and `c`, so `transit` does not chain through it.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "`usize` is not a number"
)]
mod fail_transit_through_usize {
    use entype::entype;
    use entype::nat::Nat;
    use entype::proof::UsizeBounds;

    #[entype]
    pub fn f() {
        let a = entype!({ 7 });
        let c = entype!({ 1 });
        let ab = a.below(8usize).unwrap();
        let bc = 0usize.below(c).unwrap();
        let _ = ab.transit(bc);
    }
}

/// A proof made without a check is `unsafe`: indexing trusts it.
#[subcrate(::entype, should_error = "E0133", should_error = "unsafe")]
mod fail_proof_new_unchecked_needs_unsafe {
    use entype::algebra::{U0, U2, U5};
    use entype::proof::InRange;

    pub fn f() {
        let _ = InRange::<U0, _, U2>::new_unchecked(U5::default());
    }
}

/// A number lies in a range by its type only where the types order it: two
/// labels need a proof checked at run time.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in"
)]
mod fail_in_range_unordered_labels {
    use entype::algebra::U0;
    use entype::entype;
    use entype::proof::Within;

    fn shows_below<N, P: Within<U0, N>>(_: P, _: N) {}

    #[entype]
    pub fn f() {
        let a = entype!({ 1 });
        let n = entype!({ 4 });
        shows_below(a, n);
    }
}

/// `split_at` needs evidence that the point is at most the length: 4 of 3 is
/// refused.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in"
)]
mod fail_split_past_the_end {
    use entype::algebra::{U3, U4, Z};
    use entype::array::Array;
    use entype::iter::{FixedIterator, range};

    pub fn f() {
        let v: Array<U3, usize> = range(Z, U3::default()).collect();
        let _ = v.split_at(U4::default());
    }
}

/// `take` needs evidence that it takes at most the count: 7 of 5 is refused.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in"
)]
mod fail_take_more_than_count {
    use entype::algebra::{U5, U7, Z};
    use entype::iter::{FixedIterator, range};

    pub fn f() {
        let _ = range(Z, U5::default()).take(U7::default());
    }
}

/// An array takes a label as an index only with evidence that it is below the
/// length: two unrelated labels have none.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in",
    should_spanned = "a[i]"
)]
mod fail_index_by_unordered_label {
    use entype::algebra::Z;
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, range};

    #[entype]
    pub fn f() {
        let i = entype!({ 1 });
        let n = entype!({ 3 });
        let a: Array<_, _> = range(Z, n).collect();
        let _ = a[i];
    }
}

/// `i <= n` does not show `i < n`, so a proof from `at_most` is no index.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in",
    should_spanned = "a[p]"
)]
mod fail_index_by_le_proof {
    use entype::algebra::Z;
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, range};
    use entype::nat::Nat;

    #[entype]
    pub fn f() {
        let i = entype!({ 1 });
        let n = entype!({ 3 });
        let a: Array<_, _> = range(Z, n).collect();
        let p = i.at_most(n).unwrap();
        let _ = a[p];
    }
}

/// A position is below the count it was found in, and says nothing about an
/// array of another length.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "does not show that a number lies in",
    should_spanned = "b[at]"
)]
mod fail_position_in_another_length {
    use entype::algebra::Z;
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, range};

    #[entype]
    pub fn f() {
        let n = entype!({ 3 });
        let m = entype!({ 3 });
        let a: Array<_, _> = range(Z, n).collect();
        let b: Array<_, _> = range(Z, m).collect();
        let at = a.fixed_iter().position(|&x| x == 1).unwrap();
        let _ = b[at];
    }
}

/// The point of a label: two runtime numbers with different names are different
/// types, so containers built at them cannot be combined. Without labels both
/// of these would be arrays of one length type, this would compile, and code
/// relying on the two lengths agreeing would get two that differ.
#[subcrate(::entype, should_error = "E0308", should_spanned = "cols")]
mod fail_label_mismatch {
    use entype::algebra::Z;
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, range};
    use entype::nat::Nat;

    /// Needs two arrays of one length.
    fn pair<D: Nat>(_: Array<D, i32>, _: Array<D, i32>) {}

    #[entype]
    pub fn f() {
        let r = entype!({ 3 });
        let c = entype!({ 3 });
        let rows: Array<_, i32> = range(Z, r).map(|i| i as i32).collect();
        let cols: Array<_, i32> = range(Z, c).map(|i| i as i32).collect();
        pair(rows, cols);
    }
}

/// Two products of different numbers must not be one type.
///
/// The degree-2 block indexes monomials by a non-decreasing pair, so `r*r`
/// sits at row 0 offset 0 and `r*c` at row 0 offset 1. If the frame-shifting
/// in the normal form were wrong they would collide, and an array of length `r*r`
/// would silently accept one of length `r*c`.
#[subcrate(::entype, should_error = "E0308", should_spanned = "r.nat_mul(c)")]
mod fail_distinct_products_unify {
    use entype::algebra::NatMul;
    use entype::entype;

    fn same_type<T>(_: T, _: T) {}

    #[entype]
    pub fn f() {
        let r = entype!({ 2 });
        let c = entype!({ 3 });
        same_type(r.nat_mul(r), r.nat_mul(c));
    }
}

/// A number arriving from outside has been labeled by nobody, so a label does
/// not deserialize: only `entype!` gives labels.
///
/// Read a `usize` and label it with `entype!`.
#[subcrate(
    ::entype,
    ::serde_json,
    should_error = "E0277",
    should_error = "Deserialize",
    should_spanned = "serde_json::from_str(\"5\")"
)]
mod fail_label_deserialize_named {
    use entype::entype;

    fn same_type<T>(_: T, _: T) {}

    #[entype]
    pub fn f() {
        let n = entype!({ 5 });
        let m = serde_json::from_str("5").unwrap();
        same_type(n, m);
    }
}

/// Like a label, an `Array` with a labeled length does not deserialize; only
/// a static length does. So input cannot give its length a label.
#[subcrate(
    ::entype,
    ::serde_json,
    should_error = "E0277",
    should_error = "Deserialize",
    should_spanned = "serde_json::from_str(\"[1, 2]\")"
)]
mod fail_label_deserialize_array {
    use entype::algebra::Z;
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, range};

    fn same_type<T>(_: T, _: T) {}

    #[entype]
    pub fn f() {
        let n = entype!({ 2 });
        let a: Array<_, i32> = range(Z, n).map(|i| i as i32).collect();
        let b = serde_json::from_str("[1, 2]").unwrap();
        same_type(a, b);
    }
}

/// A leading zero, as in `D0<Z>`, would be a second type for a number, and the
/// comparisons in the types would get it wrong: `D1<D0<Z>>` is 1, yet it would
/// compare as larger than 7. So `D0` is a number only over a tail that has a
/// predecessor (`StaticDec`), which `Z` does not. The error names the whole
/// type: the impls of `Nat` are `do_not_recommend`, so rustc does not go on to
/// `StaticDec` and list the digit types.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "`D1<D0<Z>>` is not a number",
    should_not_error = "StaticDec"
)]
mod fail_leading_zero_is_not_a_number {
    use entype::algebra::{D0, D1, Z};
    use entype::nat::Nat;

    fn number<N: Nat>(_: N) {}

    pub fn f() {
        number(D1::<D0<Z>>::default());
    }
}

/// `n * k - k` is `(n - 1) * k`, with `n` of a lower context as the
/// coefficient, and `n` may be 0: not proven.
#[subcrate(::entype, should_error = "cannot subtract")]
mod fail_coefficient_goes_negative {
    use entype::algebra::{NatMul, NatSub};
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let n = entype!({ 1 });
        {
            let k = entype!({ 2 }); // a block inside: the context with the larger key
            n.nat_mul(k).nat_sub(k).value()
        }
    }
}

/// `Ctx` is invariant in its lifetime: no subtyping merges two binders'
/// contexts.
#[subcrate(::entype, should_error = "lifetime may not live long enough")]
mod fail_ctx_is_invariant {
    use core::marker::PhantomData;
    use entype::scope::__private::Ctx;

    pub fn shorten<'a, 'b: 'a, K>(c: PhantomData<Ctx<'b, K>>) -> PhantomData<Ctx<'a, K>> {
        c
    }

    pub fn f() {}
}

/// `Nat` is sealed: code that skips checks trusts what a number promises (one
/// value per type, true comparisons, arrays of that length), so no other crate
/// can add a number type, not even with `unsafe impl`. The seal is the
/// private supertrait `Backing`, which only the crate's number types have;
/// rustc names it and says that `Nat` is a sealed trait.
#[subcrate(::entype, should_error = "E0277", should_error = "sealed trait")]
mod fail_nat_is_sealed {
    use core::fmt;
    use entype::nat::Nat;

    #[derive(Clone, Copy, Debug, Hash)]
    struct Mine(usize);

    impl fmt::Display for Mine {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            self.0.fmt(f)
        }
    }
    impl PartialEq<usize> for Mine {
        fn eq(&self, other: &usize) -> bool {
            self.0 == *other
        }
    }
    impl PartialOrd<usize> for Mine {
        fn partial_cmp(&self, other: &usize) -> Option<core::cmp::Ordering> {
            self.0.partial_cmp(other)
        }
    }
    impl core::ops::Deref for Mine {
        type Target = usize;
        fn deref(&self) -> &usize {
            &self.0
        }
    }

    unsafe impl Nat for Mine {
        const STATIC: Option<usize> = None;
        fn value(self) -> usize {
            self.0
        }
    }
}

/// A bound `D: Nat` names the methods of `Backing`, which build and read the
/// storage of an array, but other crates cannot call them: each takes a
/// `Token`, which only `entype` can make.
#[subcrate(
    ::entype,
    should_error = "E0061",
    should_error = "`entype::sealed::Token`"
)]
mod fail_backing_needs_a_token {
    use entype::nat::Nat;

    pub fn build<D: Nat>(d: D) {
        let _ = d.repr_from_fn(|i| i);
    }
}

/// The traits whose type parameter stands for a number are sealed too, also
/// against an impl with a type of another crate's there, which the orphan
/// rules allow. Code that skips checks trusts their impls. The private
/// supertraits that seal them need a number there, or `Inf`.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "`NatCmp` is a \"sealed trait\"",
    should_error = "`NatAdd` is a \"sealed trait\"",
    should_error = "`Within` is a \"sealed trait\"",
    should_error = "`RangeStart` is a \"sealed trait\""
)]
mod fail_foreign_parameter_is_sealed {
    use entype::algebra::{Less, NatAdd, NatCmp, U0, U3, U9};
    use entype::iter::RangeStart;
    use entype::proof::Within;

    #[derive(Clone, Copy, Debug)]
    struct Mine;

    impl NatCmp<Mine> for U3 {
        type Out = Less;
    }

    impl Within<U0, Mine> for U9 {}

    impl core::ops::Add<Mine> for U3 {
        type Output = U3;
        fn add(self, _: Mine) -> U3 {
            self
        }
    }
    impl NatAdd<Mine> for U3 {}

    impl RangeStart<Mine> for U3 {
        type Count = U0;
        fn bounds(self, _: Mine) -> (usize, usize, U0) {
            (0, 0, U0)
        }
    }
}

/// No code outside the crate makes a label from a bare `usize`, not even with
/// `unsafe`: there is no `new_unchecked`. Labels come from `entype!`, and
/// `same_as` moves a number under a label after a check.
#[subcrate(::entype, should_error = "E0599", should_spanned = "new_unchecked")]
mod fail_no_new_unchecked {
    use entype::poly::Poly;

    pub fn f() {
        let _ = unsafe { Poly::<(), ()>::new_unchecked(3) };
    }
}

/// `from_storage` takes its length from the storage's type, so it is offered
/// only for static numbers, not for every number. For a labeled one it would
/// make up a label from a `Vec`'s length; `try_from_storage_with` checks
/// against a number that is already labeled.
#[subcrate(::entype, should_error = "E0599", should_spanned = "from_storage")]
mod fail_from_storage_labeled {
    use entype::array::Array;
    use entype::nat::Nat;

    pub fn f<N: Nat>(_: N) -> Array<N, i32> {
        Array::<N, i32>::from_storage(Vec::new())
    }
}

/// An operand of `Nat!` that is not a number, beside a number of a type
/// parameter: `Nat!` writes `N + String` as `Sum<N, String>`, `Add`'s
/// `Output`, and `N` has no `Add<String>`, which core's message for `Add`
/// says. (Beside a static number or a label, it is "is not a number": their
/// `Add` impls take numbers only.)
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "cannot add `String` to `N`"
)]
mod fail_nat_operand_not_a_number {
    use entype::nat::Nat;

    pub fn f<N: Nat>(_: Nat!(N + String)) {}
}

/// A generic static operand needs its arithmetic stated as bounds: `N: Static`
/// gives no `Add`. The error is core's message for `Add`, which names the
/// sum.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "cannot add `D3<Z>` to `N`"
)]
mod fail_nat_generic_needs_bound {
    use entype::nat::Nat;
    use entype::nat::Static;

    pub fn f<N: Static>(_: Nat!(N + 3)) {}
}

/// Two contexts that differ only in their invariant lifetime, as the contexts
/// of two runs of one block do, do not combine; the compiler reports it as a
/// lifetime error, since trait impls cannot tell lifetimes apart. The labels'
/// types are named through the crate's hidden paths, which only a test like
/// this one needs.
#[subcrate(::entype, should_error = "lifetime may not live long enough")]
mod fail_label_context_lifetime {
    use entype::algebra::NatAdd;
    use entype::algebra::U0;
    use entype::nat::__private::Dynamic;
    use entype::nat::Nat;
    use entype::scope::__private::{Ctx, RootKey};

    pub fn f<'a, 'b>(x: Dynamic<Ctx<'a, RootKey>, U0>, y: Dynamic<Ctx<'b, RootKey>, U0>) -> usize {
        x.nat_add(y).value()
    }
}

/// `zip_exact` takes only a fixed iterator of the same length type, so no item
/// is left over. Two labels are two lengths, even when the values agree.
#[subcrate(::entype, should_error = "E0271", should_error = "COUNT")]
mod fail_fixed_zip_exact_other_length {
    use entype::algebra::Z;
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, IntoFixedIterator, range};

    #[entype]
    pub fn f() {
        let m = entype!({ 2 });
        let n = entype!({ 2 });
        let a: Array<_, _> = range(Z, m).map(|i| i).collect();
        let b: Array<_, _> = range(Z, n).map(|i| i).collect();
        let _ = a.into_fixed_iter().zip_exact(b.into_fixed_iter());
    }
}

/// `zip` stops at the shorter, so its length is the minimum, which exists only
/// where the types decide which length is smaller. For two labels they do not.
#[subcrate(::entype, should_error = "E0277", should_error = "NatMin")]
mod fail_fixed_zip_undecided_length {
    use entype::algebra::Z;
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, IntoFixedIterator, range};

    #[entype]
    pub fn f() {
        let m = entype!({ 2 });
        let n = entype!({ 3 });
        let a: Array<_, _> = range(Z, m).map(|i| i).collect();
        let b: Array<_, _> = range(Z, n).map(|i| i).collect();
        let _ = a.into_fixed_iter().zip(b.into_fixed_iter());
    }
}

/// `range` counts `end - start`, which exists only where the types prove
/// `start <= end`. From 5 down to 2 it does not.
#[subcrate(::entype, should_error = "E0277")]
mod fail_range_backwards {
    use entype::algebra::{U2, U5};
    use entype::iter::range;

    pub fn f() {
        let _ = range(U5::default(), U2::default());
    }
}

/// Two labels are two unrelated numbers, so `m - n` is not proven.
#[subcrate(::entype, should_error = "E0277")]
mod fail_range_unordered_labels {
    use entype::entype;
    use entype::iter::range;

    #[entype]
    pub fn f() {
        let n = entype!({ 2 });
        let m = entype!({ 5 });
        let _ = range(n, m);
    }
}

/// 3 columns and 2 rows differ by type: `dot` takes a matrix whose rows have
/// the type of the columns.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0271",
    should_error = "expected `D3<Z>`, found `D2<Z>`"
)]
mod fail_dot_of_unequal_inner_sizes {
    use entype::algebra::{U2, U3};
    use entype_matrix::{MatrixExt, RowMajor};

    pub fn f() {
        let a = RowMajor::from_fn_with(U2::default(), U3::default(), |r, c| r + c);
        let b = RowMajor::from_fn_with(U2::default(), U2::default(), |r, c| r * c);
        let _ = a.dot(&b);
    }
}

/// Two labels are two numbers, even with equal values: `dot` needs them shown
/// equal on purpose first, as with `if_equal`.
#[subcrate(::entype, ::entype_matrix, should_error = "E0271")]
mod fail_dot_of_two_labels {
    use entype::entype;
    use entype_matrix::{MatrixExt, RowMajor};

    #[entype]
    pub fn f(x: usize, y: usize) {
        let rows = entype!(x);
        let cols = entype!(y);
        let m = RowMajor::from_fn_with(rows, cols, |r, c| r + c);
        let _ = m.dot(&m);
    }
}

/// `flatten` needs the count of each inner iterator from its type alone, so a
/// labeled inner count is refused.
#[subcrate(::entype, should_error = "E0277", should_error = "Static")]
mod fail_flatten_labeled_inner_count {
    use entype::algebra::{U2, Z};
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, IntoFixedIterator, range};

    #[entype]
    pub fn f() {
        let n = entype!({ 3 });
        let rows: Array<_, Array<_, _>> = range(Z, <U2>::default())
            .map(|_| range(Z, n).map(|c| c).collect())
            .collect();
        let _ = rows.into_fixed_iter().flatten();
    }
}

/// `FixedIterator::next_unchecked` returns an item, not an `Option`, so calling
/// it more often than the count is undefined behavior: it takes `unsafe`.
#[subcrate(::entype, should_error = "E0133")]
mod fail_fixed_next_needs_unsafe {
    use entype::algebra::{U2, Z};
    use entype::array::Array;
    use entype::iter::{FixedIterator, IntoFixedIterator, range};

    pub fn f() {
        let a: Array<U2, i32> = range(Z, <U2>::default()).map(|i| i as i32).collect();
        let mut it = a.into_fixed_iter();
        let _ = it.next_unchecked();
    }
}

/// `entype!` binds a label only in a statement of its block, where `#[entype]`
/// can take it out and run it first: as a `let`'s value, or in one as an
/// element, a field or an argument. Inside an operator it is an error that
/// says so, at the call, and the only one.
#[subcrate(
    ::entype,
    should_error = "binds a label only in a statement of its block",
    should_spanned = "entype!(v)",
    error_count = 1
)]
mod fail_entype_in_expression {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let n = entype!({ 1 });
        n.value() + entype!(v).value()
    }
}

/// Nor in the arguments of a method called on a value that something before it
/// worked out, here `n.nat_add(n)`: that runs before the argument, and cannot
/// be moved to a statement of its own without changing when its temporary value
/// is dropped.
#[subcrate(
    ::entype,
    should_error = "binds a label only in a statement of its block",
    should_spanned = "entype!(v)",
    error_count = 1
)]
mod fail_entype_in_a_method_of_a_value {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let n = entype!({ 1 });
        n.nat_add(n).nat_add(entype!(v)).value()
    }
}

/// Two `entype!` calls in one value bind two labels, of two types, even with
/// one value: they do not mix without combining.
#[subcrate(::entype, should_error = "E0308")]
mod fail_entype_two_calls_in_a_tuple_are_two_labels {
    use entype::entype;

    fn same<T>(_: T, _: T) {}

    #[entype]
    pub fn f(v: usize) {
        let (a, b) = (entype!(v), entype!(v));
        same(a, b);
    }
}

/// So an array cannot hold a label and any other element: its elements have
/// one type, and the label's is its own. `#[entype]` says so at each such
/// `entype!` call, and rustc adds nothing after it.
#[subcrate(
    ::entype,
    should_error = "`entype!` cannot share an array with another element",
    should_error = "use a tuple",
    should_spanned = "entype!(v)",
    should_spanned = "entype!(w)",
    error_count = 3
)]
mod fail_entype_with_another_element_in_an_array {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize, w: usize, x: usize) -> usize {
        let [a, b] = [entype!(v), entype!(w)];
        let (y, [c, z]) = (1usize, [entype!(v), x]);
        a.value() + b.value() + c + y + z
    }
}

/// Nor can `..base` fill the rest of a struct whose field has a new label:
/// the struct keeps the base's type, and no other value has the new label.
#[subcrate(
    ::entype,
    should_error = "`entype!` cannot fill a field of a struct update",
    should_error = "write every field",
    should_spanned = "entype!(v)",
    error_count = 1
)]
mod fail_entype_in_a_struct_update {
    use entype::entype;

    pub struct Pair<A, B> {
        pub a: A,
        pub b: B,
    }

    #[entype]
    pub fn f(v: usize) -> usize {
        let base = Pair {
            a: 0usize,
            b: 2usize,
        };
        let p = Pair {
            a: entype!(v),
            ..base
        };
        p.b
    }
}

/// Not in index brackets: the same error, at the call, and the only one.
#[subcrate(
    ::entype,
    should_error = "`entype!` cannot be here",
    should_error = "bind it first",
    should_spanned = "entype!(v)",
    error_count = 1
)]
mod fail_entype_in_index_brackets {
    use entype::entype;

    #[entype]
    pub fn f(v: usize, xs: &[usize]) -> usize {
        xs[entype!(v)]
    }
}

/// Not in a closure that is part of a value: a closure's body binds labels only
/// in statements of its own block.
#[subcrate(
    ::entype,
    should_error = "`entype!` cannot be here",
    should_error = "bind it first",
    should_spanned = "entype!(w)",
    error_count = 1
)]
mod fail_entype_in_a_closure_in_a_value {
    use entype::entype;

    #[entype]
    pub fn f() -> usize {
        let g = |w: usize| entype!(w);
        0
    }
}

/// Not after `..`.
#[subcrate(
    ::entype,
    should_error = "`entype!` cannot be here",
    should_error = "bind it first",
    should_spanned = "entype!(v)",
    error_count = 1
)]
mod fail_entype_after_range_dots {
    use entype::entype;

    #[entype]
    pub fn f(v: usize) -> usize {
        let r = 0..entype!(v);
        0
    }
}

/// Not as the value assigned to a field: only `PATH = …` is taken apart.
#[subcrate(
    ::entype,
    should_error = "`entype!` cannot be here",
    should_error = "bind it first",
    should_spanned = "entype!(v)",
    error_count = 1
)]
mod fail_entype_assigned_to_a_field {
    use entype::entype;

    pub struct S<N> {
        pub x: N,
    }

    #[entype]
    pub fn f<N>(s: &mut S<N>, v: usize) {
        s.x = entype!(v);
    }
}

/// A label bound in a tuple does not outlive its block either. The block's
/// place is named after the variable that takes the statement's first label,
/// here `a`, so rustc's error names it, as for `let a = entype!(..);`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`a` does not live long enough",
    should_spanned = "a",
    error_count = 1
)]
mod fail_entype_label_of_a_tuple_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let kept;
        {
            let (x, a) = (1usize, entype!({ 2 }));
            kept = a;
            let _ = x;
        }
        kept.value()
    }
}

/// The same through a struct pattern's shorthand field, `a`, matched by name
/// whatever the order of the literal's fields.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`a` does not live long enough",
    should_spanned = "a",
    error_count = 1
)]
mod fail_entype_label_of_a_struct_field_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    pub struct Pair<A, B> {
        pub a: A,
        pub b: B,
    }

    #[entype]
    pub fn f() -> usize {
        let kept;
        {
            let Pair { a, b } = Pair {
                b: 1usize,
                a: entype!({ 2 }),
            };
            kept = a;
            let _ = b;
        }
        kept.value()
    }
}

/// When one name takes the whole value, the error names it, `p`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`p` does not live long enough",
    should_spanned = "p",
    error_count = 1
)]
mod fail_entype_label_in_a_named_value_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let kept;
        {
            let p = (1usize, entype!({ 2 }));
            kept = p.1;
        }
        kept.value()
    }
}

/// With no variable to name the place after, as in an assignment, the error
/// names `label`, at the `entype!` call that made it.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    should_not_error = "temporary value",
    error_count = 1
)]
mod fail_entype_label_of_an_assignment_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let kept;
        {
            kept = Some(entype!({ 2 }));
        }
        kept.map_or(0, |n| n.value())
    }
}

/// A label from a `let … else`, kept past its block, is refused too. Its
/// pattern, `Some(n)`, is not a tuple, an array or a struct pattern, so the
/// error names `label`, at `entype`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    error_count = 1
)]
mod fail_entype_label_of_a_let_else_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let kept;
        {
            let Some(n) = Some(entype!({ 2 })) else {
                return 0;
            };
            kept = n;
        }
        kept.value()
    }
}

/// The same for a label passed on by an expression statement.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    error_count = 1
)]
mod fail_entype_label_of_an_expression_statement_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let mut slot = None;
        {
            slot.replace(entype!({ 2 }));
        }
        slot.unwrap().value()
    }
}

/// The same for a label in a block's last expression, the block's value.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    error_count = 1
)]
mod fail_entype_label_of_a_last_expression_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let kept = { Some(entype!({ 2 })) };
        kept.unwrap().value()
    }
}

/// Nor is it the value of a `let` in a condition: `if let`, `while let` and
/// let chains.
#[subcrate(
    ::entype,
    should_error = "cannot be the value of `if let`, `while let` or a let chain",
    should_spanned = "entype!(v)"
)]
mod fail_entype_in_condition {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        if let n = entype!(v) { n.value() } else { 0 }
    }
}

/// A `entype!` that a `macro_rules!` passes in as `$e:expr` gets the same
/// errors as one written in place: here next to an operator, at the call.
#[subcrate(
    ::entype,
    should_error = "`entype!` cannot be here",
    should_error = "bind it first",
    should_spanned = "entype!(v)",
    error_count = 1
)]
mod fail_entype_fragment_next_to_an_operator {
    use entype::entype;

    macro_rules! plus_one {
        ($v:ident, $e:expr) => {
            #[entype]
            pub fn f($v: usize) -> usize {
                let x = $e + 1;
                x
            }
        };
    }

    plus_one!(v, entype!(v));
}

/// The same as the value of `if let`.
#[subcrate(
    ::entype,
    should_error = "cannot be the value of `if let`, `while let` or a let chain",
    should_spanned = "entype!(v)"
)]
mod fail_entype_fragment_in_condition {
    use entype::entype;
    use entype::nat::Nat;

    macro_rules! condition {
        ($v:ident, $e:expr) => {
            #[entype]
            pub fn f($v: usize) -> usize {
                if let n = $e { n.value() } else { 0 }
            }
        };
    }

    condition!(v, entype!(v));
}

/// The attribute cannot see what another macro does with its arguments: one
/// error, the attribute's, also when the macro expands them as code.
#[subcrate(
    ::entype,
    should_error = "cannot see what another macro makes of its arguments",
    should_spanned = "entype!(v)",
    error_count = 1
)]
mod fail_entype_in_macro_arguments {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) {
        println!("{}", entype!(v).value());
    }
}

/// The same error, and the only one, for a macro that does not expand its
/// arguments as code, and for one that expands them twice.
#[subcrate(
    ::entype,
    should_error = "cannot see what another macro makes of its arguments",
    should_spanned = "entype!(v)",
    should_spanned = "entype!(w)",
    error_count = 2
)]
mod fail_entype_in_macro_arguments_not_expanded_or_twice {
    use entype::entype;
    use entype::nat::Nat;

    macro_rules! twice {
        ($e:expr) => {
            $e + $e
        };
    }

    #[entype]
    pub fn f(v: usize, w: usize) -> usize {
        let s = stringify!(entype!(v));
        s.len() + twice!(entype!(w).value())
    }
}

/// Nor what a `macro_rules!` body expands to: the error comes where the macro
/// is used, once.
#[subcrate(
    ::entype,
    should_error = "cannot see what a `macro_rules!` body expands to",
    should_spanned = "entype!({ 1 })",
    error_count = 1
)]
mod fail_entype_in_macro_rules {
    use entype::entype;

    #[entype]
    pub fn f() {
        macro_rules! label {
            () => {
                let _n = entype!({ 1 });
            };
        }
        label!();
    }
}

/// A nested `fn` is a function of its own: the attribute leaves it as it is,
/// since its attribute could be `#[entype]` under another name. Without one,
/// `entype!` in it is rustc's own error, as in any function without
/// `#[entype]`.
#[subcrate(
    ::entype,
    should_error = "cannot find macro `entype` in this scope",
    should_spanned = "entype",
    error_count = 1
)]
mod fail_entype_in_nested_fn {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        fn inner(v: usize) -> usize {
            let n = entype!(v);
            n.value()
        }
        inner(v)
    }
}

/// A `const fn` cannot bind labels: one error, at `const`.
#[subcrate(
    ::entype,
    should_error = "`#[entype]` cannot bind labels in a `const fn`",
    should_spanned = "const",
    error_count = 1
)]
mod fail_entype_in_a_const_fn {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub const fn f(v: usize) -> usize {
        let n = entype!(v);
        n.value()
    }
}

/// `entype!()` with no value says what to write, at the call's parentheses.
#[subcrate(
    ::entype,
    should_error = "`entype!` takes a value",
    should_spanned = "()",
    error_count = 1
)]
mod fail_entype_with_no_value {
    use entype::entype;

    #[entype]
    pub fn f() {
        let _n = entype!();
    }
}

/// rustc's errors about a `entype!` call's value point at the call, not at the
/// attribute: a value that is neither a `usize` nor an iterator of exact
/// size, in the body and as the first label of a block, and an iterator form
/// whose value is no iterator (one error on nightly, two on rustc 1.88, all
/// at the call).
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "`entype!` takes a `usize` or an iterator of exact size, not `u32`",
    should_spanned = "entype",
    should_not_spanned = "#[entype]"
)]
mod fail_entype_values_of_other_types {
    use entype::entype;

    #[entype]
    pub fn f(v: usize, w: u32, x: u32) {
        let _a = entype!(w);
        let _b = entype!(iter v);
        {
            let _c = entype!(x);
        }
    }
}

/// A label in a `let` with a type it does not have: the error is at the call.
#[subcrate(
    ::entype,
    should_error = "E0308",
    should_spanned = "entype",
    error_count = 1
)]
mod fail_entype_label_in_a_let_of_another_type {
    use entype::entype;

    #[entype]
    pub fn f(v: usize) {
        let _b: u32 = entype!(v);
    }
}

/// Without `#[entype]`, `entype!` is the attribute's name: rustc says so. The
/// attribute and a `entype!` macro cannot share the name in one module, so this
/// is rustc's own message, not the crate's.
#[subcrate(
    ::entype,
    should_error = "cannot find macro `entype` in this scope",
    should_error = "is imported here, but it is an attribute: `#[entype]`"
)]
mod fail_entype_without_attribute {
    use entype::entype;
    use entype::nat::Nat;

    pub fn f(v: usize) -> usize {
        let n = entype!(v);
        n.value()
    }
}

/// A `let` with nothing after it yet, as an editor sees while it is typed,
/// at the end of the body and of an inner block: the errors are rustc's own
/// about the missing pattern. The rest of each body is still expanded, so,
/// unlike above, rustc does not report `entype!` as unknown. The functions are
/// in a `macro_rules!` body because this file has to parse.
#[subcrate(
    ::entype,
    should_error = "expected pattern, found `}`",
    should_not_error = "panicked",
    should_not_error = "cannot find macro `entype`"
)]
mod fail_entype_let_being_typed {
    use entype::entype;

    macro_rules! typing {
        () => {
            #[entype]
            pub fn f(v: usize) -> usize {
                let n = entype!(v);
                let
            }

            #[entype]
            pub fn g(v: usize) {
                let n = entype!(v);
                if true {
                    let m = entype!(v);
                    let
                }
            }
        };
    }

    typing!();
}

/// A label cannot outlive the block that binds it: its context's lifetime is
/// a borrow of a local there. The error names the block's first label.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_spanned = "n"
)]
mod fail_entype_label_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let kept;
        {
            let n = entype!({ 1 });
            kept = n;
        }
        kept.value()
    }
}

/// A block in a loop is a context per round, all with one key: a label kept
/// past its round is refused, so two labels of one type and two values never
/// meet.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_spanned = "n"
)]
mod fail_entype_label_of_a_round {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let mut all = Vec::new();
        for i in 0..2 {
            let n = entype!(i);
            all.push(n);
        }
        all[0].nat_add(all[1]).value()
    }
}

/// Two sibling blocks have one key, one level below the function's: their
/// labels do not meet, since neither outlives its block.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`a` does not live long enough",
    should_spanned = "a"
)]
mod fail_entype_sibling_blocks {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let mut first = None;
        {
            let a = entype!({ 1 });
            first = Some(a);
        }
        {
            let b = entype!({ 2 });
            first.unwrap().nat_add(b).value()
        }
    }
}

/// Two rounds of one block have one key: a label carried from one round into
/// the next, to meet that round's label, is refused.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_spanned = "n"
)]
mod fail_entype_label_carried_to_the_next_round {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f() -> usize {
        let mut prev = None;
        let mut total = 0;
        for i in 0..3 {
            let n = entype!(i);
            if let Some(p) = prev.replace(n) {
                total += n.nat_add(p).value();
            }
        }
        total
    }
}

/// Labels of every round pushed into one `Vec`, which is never used after the
/// loop: it still is in the next round, by its `push`, after the round before
/// dropped what its label borrows. So the `Vec` never holds two rounds'
/// labels, one type with two values.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`b` does not live long enough",
    should_spanned = "b",
    error_count = 1
)]
mod fail_entype_labels_of_rounds_in_one_vec {
    use entype::entype;

    #[entype]
    pub fn f() {
        let mut v = Vec::new();
        for a in 0..10 {
            let b = entype!(a);
            v.push(b);
        }
    }
}

/// Clearing the `Vec` in each round does not help: the borrow checker goes by
/// the `Vec`'s type, not by what it holds.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`b` does not live long enough",
    should_spanned = "b",
    error_count = 1
)]
mod fail_entype_labels_of_rounds_in_a_cleared_vec {
    use entype::entype;

    #[entype]
    pub fn f() {
        let mut v = Vec::new();
        for a in 0..10 {
            let b = entype!(a);
            v.push(b);
            v.clear();
        }
    }
}

/// Labels of every round pushed into one `Vec` with `v.push(entype!(a))`,
/// without a `let`: refused as when each is bound first, since the `Vec` is
/// used again in the next round, after the round before dropped what its label
/// borrows. The error names `label`, at the call.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    error_count = 1
)]
mod fail_entype_labels_of_rounds_pushed_in_one_vec {
    use entype::entype;

    #[entype]
    pub fn f() {
        let mut v = Vec::new();
        for a in 0..10 {
            v.push(entype!(a));
        }
    }
}

/// Nor does a closure: its body is a context of its own each time it is
/// called, so a label of it cannot be its result, and `collect` cannot gather
/// the labels of several calls.
#[subcrate(
    ::entype,
    should_error = "E0515",
    should_error = "cannot return value referencing local variable `b`",
    error_count = 1
)]
mod fail_entype_labels_of_closure_calls_collected {
    use entype::entype;

    #[entype]
    pub fn f() -> usize {
        let v: Vec<_> = (0..10)
            .map(|a| {
                let b = entype!(a);
                b
            })
            .collect();
        v.len()
    }
}

/// The first label of a block and the first label of the block around it,
/// here the function's body, both take slot 0, and no drop guard keeps their
/// places' lifetimes apart: the inner block's key, one level deeper, does.
#[subcrate(::entype, should_error = "E0308")]
mod fail_entype_block_and_the_one_around_it {
    use entype::entype;

    fn same<T>(_: T, _: T) {}

    #[entype]
    pub fn f() {
        let n = entype!({ 1 });
        {
            let k = entype!({ 2 });
            same(n, k);
        }
    }
}

/// Two calls of one function have one key and two lifetimes: labels of the
/// two never meet, here through callbacks that each get one call's label. The
/// callback's type spells the label's type out by hand, with the hidden
/// `Dynamic` (`#[entype]` writes no label's type into a signature): the
/// lifetimes keep the labels apart whatever a signature says.
#[subcrate(
    ::entype,
    should_error = "E0521",
    should_error = "borrowed data escapes outside of closure"
)]
mod fail_entype_labels_of_two_calls {
    use entype::algebra::{NatAdd, U0};
    use entype::entype;
    use entype::nat::__private::Dynamic;
    use entype::nat::Nat;
    use entype::scope::__private::site::{End, S7, S15};
    use entype::scope::__private::{Ctx, SiteKey};

    #[entype(id = 7)]
    pub fn with_label(
        v: usize,
        g: impl for<'h> FnOnce(Dynamic<Ctx<'h, SiteKey<S15<S7<End>>>>, U0>) -> usize,
    ) -> usize {
        let n = entype!(v);
        g(n)
    }

    pub fn f() -> usize {
        with_label(1, |a| with_label(2, |b| a.nat_add(b).value()))
    }
}

// Errors about a label kept past its block name the block's first label:
// `NAME` of `entype!(NAME @ ..)`, else the variable that takes it, else
// `label`, at the `entype!` call. The function's body is a block like any
// other, so the same holds for a label that leaves the function. No error
// speaks of the code the attribute writes: no local of its own, no binder
// type, no closure.

/// A named label kept past its block: the error names it, `A1`, at its name.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`A1` does not live long enough",
    should_error = "`A1` dropped here while still borrowed",
    should_spanned = "A1",
    should_not_error = "__entype",
    should_not_error = "Binder",
    should_not_error = "closure",
    error_count = 1
)]
mod fail_entype_named_label_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let kept;
        {
            let n = entype!(A1 @ v);
            kept = n;
        }
        kept.value()
    }
}

/// Named labels of a loop's rounds gathered in one `Vec`: the error names the
/// round's label, `B1`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`B1` does not live long enough",
    should_spanned = "B1",
    should_not_error = "__entype",
    should_not_error = "Binder",
    error_count = 1
)]
mod fail_entype_named_labels_of_rounds_in_one_vec {
    use entype::entype;

    #[entype]
    pub fn f() -> usize {
        let mut all = Vec::new();
        for a in 0..3 {
            let b = entype!(B1 @ a);
            all.push(b);
        }
        all.len()
    }
}

/// A sum with a label of a block, used after the block: the error names the
/// variable that takes the label, `n`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_spanned = "n",
    should_not_error = "__entype",
    error_count = 1
)]
mod fail_entype_sum_with_a_label_after_its_block {
    use entype::algebra::{NatAdd, U1};
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let s = {
            let n = entype!(v);
            n.nat_add(U1::default())
        };
        s.value()
    }
}

/// The same with a named label: the error names `A1`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`A1` does not live long enough",
    should_spanned = "A1",
    should_not_error = "__entype",
    error_count = 1
)]
mod fail_entype_sum_with_a_named_label_after_its_block {
    use entype::algebra::{NatAdd, U1};
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let s = {
            let n = entype!(A1 @ v);
            n.nat_add(U1::default())
        };
        s.value()
    }
}

/// The same with a label no variable takes whole: the error names `label`,
/// at the `entype!` call.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    should_not_error = "__entype",
    should_not_error = "temporary value",
    error_count = 1
)]
mod fail_entype_sum_with_an_unnamed_label_after_its_block {
    use entype::algebra::{NatAdd, U1};
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let s = {
            let mut x = None;
            x = Some(entype!(v));
            x.unwrap().nat_add(U1::default())
        };
        s.value()
    }
}

/// A named label that a closure's body returns: rustc's error about the
/// returned value names `A1`.
#[subcrate(
    ::entype,
    should_error = "E0515",
    should_error = "cannot return value referencing local variable `A1`",
    should_spanned = "A1",
    should_not_error = "__entype",
    error_count = 1
)]
mod fail_entype_named_label_returned_from_a_closure {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let c = || {
            let n = entype!(A1 @ v);
            n
        };
        c().value()
    }
}

/// An unnamed one: the error names `label`, at the `entype!` call.
#[subcrate(
    ::entype,
    should_error = "E0515",
    should_error = "cannot return value referencing local variable `label`",
    should_spanned = "entype",
    should_not_error = "__entype",
    should_not_error = "temporary value",
    error_count = 1
)]
mod fail_entype_unnamed_label_returned_from_a_closure {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let c = || {
            let w = v + 1;
            Some(entype!(w))
        };
        c().map_or(0, |n| n.value())
    }
}

/// A label of the function's body returned as `impl Nat`: the body is a block
/// like any other, and the error names the label's variable, `n`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_spanned = "n",
    should_not_error = "__entype",
    error_count = 1
)]
mod fail_entype_label_of_the_body_returned {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> impl Nat {
        let n = entype!(v);
        n
    }
}

/// The same with a named label, `A1`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`A1` does not live long enough",
    should_spanned = "A1",
    should_not_error = "__entype",
    error_count = 1
)]
mod fail_entype_named_label_of_the_body_returned {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> impl Nat {
        let n = entype!(A1 @ v);
        n
    }
}

/// The same with the body's last expression: `label`, at the call.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    should_not_error = "__entype",
    should_not_error = "temporary value",
    error_count = 1
)]
mod fail_entype_unnamed_label_of_the_body_returned {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> impl Nat {
        entype!(v)
    }
}

/// A label of the function's body stored where the caller sees it: the error
/// is the one of a nested block, about the label, `n`, with no binder type
/// and no closure.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_error = "`n` dropped here while still borrowed",
    should_spanned = "n",
    should_not_error = "__entype",
    should_not_error = "Binder",
    should_not_error = "closure",
    error_count = 1
)]
mod fail_entype_label_of_the_body_kept_by_the_caller {
    use entype::entype;
    use std::any::Any;

    #[entype]
    pub fn f(v: usize, out: &mut Vec<Box<dyn Any>>) {
        let n = entype!(v);
        out.push(Box::new(n));
    }
}

/// The same with a named label, `A1`, assigned to the caller's place.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`A1` does not live long enough",
    should_spanned = "A1",
    should_not_error = "__entype",
    should_not_error = "Binder",
    should_not_error = "closure",
    error_count = 1
)]
mod fail_entype_named_label_of_the_body_kept_by_the_caller {
    use entype::entype;
    use std::any::Any;

    #[entype]
    pub fn f(v: usize, out: &mut Option<Box<dyn Any>>) {
        let n = entype!(A1 @ v);
        *out = Some(Box::new(n));
    }
}

/// The same with a label no variable takes: `label`, at the call.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    should_not_error = "__entype",
    should_not_error = "Binder",
    should_not_error = "closure",
    error_count = 1
)]
mod fail_entype_unnamed_label_of_the_body_kept_by_the_caller {
    use entype::entype;
    use std::any::Any;

    #[entype]
    pub fn f(v: usize, out: &mut Vec<Box<dyn Any>>) {
        out.push(Box::new(entype!(v)));
    }
}

/// A label of the function's body sent to another thread: `n`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_spanned = "n",
    should_not_error = "__entype",
    should_not_error = "Binder",
    should_not_error = "escapes the closure body",
    error_count = 1
)]
mod fail_entype_label_of_the_body_sent_to_a_thread {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) {
        let n = entype!(v);
        std::thread::spawn(move || n.value());
    }
}

/// The same with a named label, `A1`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`A1` does not live long enough",
    should_spanned = "A1",
    should_not_error = "__entype",
    should_not_error = "Binder",
    should_not_error = "escapes the closure body",
    error_count = 1
)]
mod fail_entype_named_label_of_the_body_sent_to_a_thread {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) {
        let n = entype!(A1 @ v);
        std::thread::spawn(move || n.value());
    }
}

/// The same with a label of a tuple's element: the variable that takes it,
/// `n`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_spanned = "n",
    should_not_error = "__entype",
    should_not_error = "Binder",
    should_not_error = "escapes the closure body",
    error_count = 1
)]
mod fail_entype_label_of_a_tuple_of_the_body_sent_to_a_thread {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) {
        let (n, x) = (entype!(v), 1);
        std::thread::spawn(move || n.value() + x);
    }
}

/// The same with a label passed to a call whole: `label`, at the call.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`label` does not live long enough",
    should_spanned = "entype",
    should_not_error = "__entype",
    should_not_error = "Binder",
    should_not_error = "escapes the closure body",
    error_count = 1
)]
mod fail_entype_unnamed_label_of_the_body_sent_to_a_thread {
    use entype::entype;
    use entype::nat::Nat;

    fn spawn_with<N: Nat + Send + 'static>(n: N) {
        std::thread::spawn(move || n.value());
    }

    #[entype]
    pub fn f(v: usize) {
        spawn_with(entype!(v));
    }
}

/// A label whose value reads a variable of the label's name: the place still
/// takes that name, `n`, in a hygiene of its own, so the value reads the
/// outer `n`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`n` does not live long enough",
    should_spanned = "n",
    should_not_error = "__entype",
    error_count = 1
)]
mod fail_entype_label_reading_its_name_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(n: usize) -> usize {
        let kept;
        {
            let n = entype!(n + 1);
            kept = n;
        }
        kept.value()
    }
}

/// All the labels of a block live as long as its first, so when a later
/// label is the one kept, the error still names the first, `A1`.
#[subcrate(
    ::entype,
    should_error = "E0597",
    should_error = "`A1` does not live long enough",
    should_spanned = "A1",
    error_count = 1
)]
mod fail_entype_later_label_escapes_its_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize, w: usize) -> usize {
        let kept;
        {
            let a = entype!(A1 @ v);
            let b = entype!(B1 @ w);
            kept = b;
            let _ = a;
        }
        kept.value()
    }
}

/// The name of a block's first label also names a local the attribute makes:
/// a constant of that name in scope is rustc's error at the name.
#[subcrate(
    ::entype,
    should_error = "E0530",
    should_error = "let bindings cannot shadow constants",
    should_spanned = "K",
    error_count = 1
)]
mod fail_entype_label_named_like_a_constant {
    use entype::entype;
    use entype::nat::Nat;

    const K: usize = 3;

    #[entype]
    pub fn f(v: usize) -> usize {
        let k = entype!(K @ v);
        k.value() + K
    }
}

/// `#[entype]` on a struct states equations or expressions of its type
/// parameters: with none, it has nothing to do, which is an error rather than
/// silence.
#[subcrate(
    ::entype,
    should_error = "`#[entype]` on a struct states equations or expressions of its type parameters",
    should_error = "with none, it has nothing to do",
    error_count = 1
)]
mod fail_entype_on_a_struct {
    #[entype::entype]
    pub struct S;
}

/// `#[entype]` goes on a function with a body, a struct, an enum, a union or an
/// `impl` block, not on a trait.
#[subcrate(
    ::entype,
    should_error = "`#[entype]` goes on a function with a body, a struct, an enum, a union or an `impl` block",
    error_count = 1
)]
mod fail_entype_on_a_trait {
    #[entype::entype(N + 1)]
    pub trait T<N> {}
}

/// `id` chooses the key of a function's labels: a struct has no labels.
#[subcrate(
    ::entype,
    should_error = "`id` applies only to a function",
    should_spanned = "id",
    error_count = 1
)]
mod fail_entype_id_on_a_struct {
    #[entype::entype(id = 1, N = M + 1)]
    pub struct S<M, N>(pub M, pub N);
}

/// The same for `root_key` on an `impl` block.
#[subcrate(
    ::entype,
    should_error = "`root_key` applies only to a function",
    should_spanned = "root_key",
    error_count = 1
)]
mod fail_entype_root_key_on_an_impl {
    pub struct S<N>(pub N);

    #[entype::entype(root_key, N + 1)]
    impl<N> S<N> {}
}

/// A struct's equations name its type parameters.
#[subcrate(
    ::entype,
    should_error = "`K` is not a type parameter of this struct",
    should_spanned = "K",
    error_count = 1
)]
mod fail_entype_struct_names_no_type_parameter {
    #[entype::entype(N = K + 1)]
    pub struct S<N>(pub N);
}

/// A use of a struct whose numbers do not satisfy its equation: `2 + 1` is
/// not `4`. rustc's own error, at the type.
#[subcrate(
    ::entype,
    should_error = "E0271",
    should_error = "expected `D4<Z>`, found `D3<Z>`",
    should_spanned = "S<U2, U4>",
    error_count = 1
)]
mod fail_entype_struct_equation_not_satisfied {
    use entype::algebra::{U2, U4};

    #[entype::entype(N = M + 1)]
    pub struct S<M, N>(pub M, pub N);

    pub fn g(_: S<U2, U4>) {}
}

/// An integer alone states nothing about the type parameters.
#[subcrate(
    ::entype,
    should_error = "`3` alone states nothing",
    should_spanned = "3",
    error_count = 1
)]
mod fail_entype_expression_of_an_integer_alone {
    #[entype::entype(3)]
    pub fn f<N>(_: N) {}
}

/// An expression alone needs an operand after each operator.
#[subcrate(
    ::entype,
    should_error = "an expression of `#[entype]` is made of type parameters",
    error_count = 1
)]
mod fail_entype_expression_malformed {
    #[entype::entype(A +)]
    pub fn f<A>(_: A) {}
}

/// A variable that takes a label does not name it: a label's name is given
/// where `entype!` makes it, which the error says.
#[subcrate(
    ::entype,
    should_error = "`k` is neither a type parameter of this function nor the name of one of its labels",
    should_error = "`entype!(k @ v)`",
    should_spanned = "k",
    error_count = 1
)]
mod fail_entype_expression_names_a_variable {
    use entype::entype;

    #[entype(N + k)]
    pub fn f<N>(_: N) -> usize {
        let k = entype!({ 1 });
        0
    }
}

/// `#[entype]` takes `entype = PATH`, `id = N` and `root_key`, and nothing
/// else.
#[subcrate(
    ::entype,
    should_error = "`#[entype]` takes `entype = PATH`, `id = N`, `root_key` and equations"
)]
mod fail_entype_unknown_argument {
    #[entype::entype(key = 1)]
    pub fn f(v: usize) -> usize {
        v
    }
}

/// `id` takes an integer.
#[subcrate(::entype, should_error = "`id` takes a number that fits in a `u64`")]
mod fail_entype_id_not_a_number {
    #[entype::entype(id = "one")]
    pub fn f(v: usize) -> usize {
        v
    }
}

/// `root_key` and `id` each choose the key: only one may.
#[subcrate(::entype, should_error = "`root_key` and `id` cannot both be given")]
mod fail_entype_root_key_and_id {
    #[entype::entype(root_key, id = 1)]
    pub fn f(v: usize) -> usize {
        v
    }
}

/// An argument given twice.
#[subcrate(::entype, should_error = "`id` is given twice")]
mod fail_entype_argument_twice {
    #[entype::entype(id = 1, id = 2)]
    pub fn f(v: usize) -> usize {
        v
    }
}

/// An equation cannot name a label: one type parameter would be the result
/// for every run of the label's block. The error underlines what to drop.
#[subcrate(
    ::entype,
    should_error = "an equation of `#[entype]` cannot name a label, as `K` here",
    should_error = "drop `A =` and give the expression alone, as `#[entype(B + K)]`",
    should_spanned = "A =",
    error_count = 1
)]
mod fail_entype_equation_names_a_label {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(A = B + K)]
    pub fn f<A, B>(_: B) -> usize {
        let k = entype!(K @ 1);
        k.value()
    }
}

/// A label is never the left side of an equation.
#[subcrate(
    ::entype,
    should_error = "`K` names a label: the left side of an equation of `#[entype]` is one of the function's type parameters",
    should_spanned = "K",
    error_count = 1
)]
mod fail_entype_equation_of_a_label {
    use entype::entype;
    use entype::nat::Nat;

    #[entype(K = B + 1)]
    pub fn f<B>(_: B) -> usize {
        let k = entype!(K @ 1);
        k.value()
    }
}

/// The left side of an equation is one type parameter.
#[subcrate(
    ::entype,
    should_error = "the left side of an equation of `#[entype]` is one type parameter",
    should_spanned = "A",
    error_count = 1
)]
mod fail_entype_equation_left_side_is_one_parameter {
    #[entype::entype(A + B = C)]
    pub fn f<A, B, C>() {}
}

/// Nor a name that is no type parameter of the function.
#[subcrate(
    ::entype,
    should_error = "`X` is not a type parameter of this function",
    should_spanned = "X",
    error_count = 1
)]
mod fail_entype_equation_left_side_not_a_parameter {
    #[entype::entype(X = B + C)]
    pub fn f<B, C>() {}
}

/// The operators are `+`, `-` and `*`, with `max(..)` and `min(..)`.
#[subcrate(
    ::entype,
    should_error = "`/` is not an operator of an equation of `#[entype]`",
    should_spanned = "/",
    error_count = 1
)]
mod fail_entype_equation_operator {
    #[entype::entype(A = B / C)]
    pub fn f<A, B, C>() {}
}

/// An operator needs an operand after it.
#[subcrate(
    ::entype,
    should_error = "an equation of `#[entype]` is a type parameter, `=`, and an expression",
    error_count = 1
)]
mod fail_entype_equation_malformed {
    #[entype::entype(A = B +)]
    pub fn f<A, B>() {}
}

/// The same when the operand is a `macro_rules!` fragment that matched
/// nothing, here an empty `$v:vis`: the error underlines the fragment.
#[subcrate(
    ::entype,
    should_error = "an equation of `#[entype]` is a type parameter, `=`, and an expression",
    should_spanned = "$v",
    error_count = 1
)]
mod fail_entype_equation_empty_fragment {
    use core::marker::PhantomData;
    use entype::entype;

    macro_rules! with_vis {
        ($v:vis $name:ident) => {
            #[entype(A = B + $v)]
            pub struct $name<A, B>(PhantomData<(A, B)>);
        };
    }

    with_vis!(S);
}

/// An equation states the result of an operation: `A = B` states none, and a
/// where clause cannot say that two type parameters are one.
#[subcrate(
    ::entype,
    should_error = "has no operation",
    should_spanned = "B",
    error_count = 1
)]
mod fail_entype_equation_without_operation {
    #[entype::entype(A = B)]
    pub fn f<A, B>() {}
}

/// The functions of an equation are `max(..)` and `min(..)`.
#[subcrate(
    ::entype,
    should_error = "`avg(..)` is not a function of an equation of `#[entype]`",
    should_spanned = "avg",
    error_count = 1
)]
mod fail_entype_equation_unknown_function {
    #[entype::entype(A = avg(B, C))]
    pub fn f<A, B, C>() {}
}

/// `max(..)` and `min(..)` take two arguments.
#[subcrate(
    ::entype,
    should_error = "`max(..)` takes two arguments",
    should_spanned = "(B)",
    error_count = 1
)]
mod fail_entype_equation_function_arity {
    #[entype::entype(A = max(B))]
    pub fn f<A, B>() {}
}

/// A caller whose numbers do not satisfy the equation: `2 + 3` is not `4`.
#[subcrate(
    ::entype,
    should_error = "E0308",
    should_error = "mismatched types",
    error_count = 1
)]
mod fail_entype_equation_not_satisfied {
    use entype::algebra::{NatAdd, U2, U3, U4};
    use entype::nat::Nat;

    #[entype::entype(A = B + C)]
    pub fn sum<A, B, C>(b: B, c: C) -> A {
        b.nat_add(c)
    }

    pub fn f() -> usize {
        let a: U4 = sum(U2::default(), U3::default());
        a.value()
    }
}

/// The same with the left side passed before the operands: rustc reports the
/// bound, and its "required by this bound" underlines the equation that does
/// not hold, not the whole attribute. (Above, rustc works out the left side
/// from the equation first, and the error is a type mismatch that names no
/// bound.)
#[subcrate(
    ::entype,
    should_error = "E0271",
    should_spanned = "D = (B + C) * 2",
    should_not_spanned = "#[entype(A = B + C, D = (B + C) * 2)]",
    error_count = 1
)]
mod fail_entype_equation_underlined {
    use entype::algebra::{U2, U4, U5};
    use entype::entype;

    #[entype(A = B + C, D = (B + C) * 2)]
    pub fn f<D, A, B, C>(_: D, _: A, _: B, _: C) {}

    pub fn g() {
        f(U5, U4, U2, U2);
    }
}

/// Each bound of `N + K - M` underlines its own operator in the attribute. `g`
/// passes a non-number, which cannot take the function's label (`+`), and `h`
/// takes 5 from `1 + K`, which may go below zero (`-`). They are two calls:
/// when `+` fails, rustc 1.88 does not report the `-` of the same call, as
/// nightly does, for the sum that could not be worked out.
#[subcrate(
    ::entype,
    should_error = "cannot add",
    should_error = "cannot subtract `D5<Z>`",
    should_spanned = "+",
    should_spanned = "-",
    should_not_spanned = "#[entype(N + K - M)]"
)]
mod fail_entype_expression_underlined {
    use entype::algebra::{NatSub, U1, U5};
    use entype::entype;
    use entype::nat::Nat;

    #[entype(N + K - M)]
    pub fn f<N, M>(n: N, m: M, v: usize) -> usize {
        let k = entype!(K @ v);
        n.nat_add(k).nat_sub(m).value()
    }

    pub fn g() -> usize {
        f(true, U1, 3)
    }

    pub fn h() -> usize {
        f(U1, U5, 3)
    }
}

/// `max(..)` needs numbers the types can order: two labels of a caller are
/// not, so the call does not satisfy the bound.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "NatMax",
    error_count = 1
)]
mod fail_entype_equation_max_of_two_labels {
    use entype::algebra::NatMax;
    use entype::entype;
    use entype::nat::Nat;

    #[entype(A = max(B, C))]
    pub fn larger<A, B, C>(b: B, c: C) -> A {
        b.max(c)
    }

    #[entype]
    pub fn f(v: usize, w: usize) -> usize {
        let n = entype!(v);
        let m = entype!(w);
        larger(n, m).value()
    }
}

/// `Nat!` knows the functions `max(..)` and `min(..)`.
#[subcrate(
    ::entype,
    should_error = "`avg(..)` is not a function of `Nat!`",
    error_count = 1
)]
mod fail_nat_unknown_function {
    pub type T = entype::nat::Nat!(avg(1, 2));
}

/// `max(..)` and `min(..)` in `Nat!` take two arguments.
#[subcrate(::entype, should_error = "take two arguments", error_count = 1)]
mod fail_nat_function_arity {
    pub type T = entype::nat::Nat!(max(1, 2, 3));
}

/// `Nat!` works out a subtraction of integers itself, and one below zero is
/// an error at that subtraction, before any type is written.
#[subcrate(
    ::entype,
    should_error = "`Nat!` cannot subtract 3 from 2",
    should_spanned = "2 - 3",
    error_count = 1
)]
mod fail_nat_constant_below_zero {
    pub type T = entype::nat::Nat!(1 + (2 - 3) * 4);
}

/// `-` on static numbers is `NatSub`: 0 - 1 would be negative, and the error
/// is `NatSub`'s, reached through the operator.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "NatSub",
    should_spanned = "-",
    error_count = 1
)]
mod fail_operator_sub_negative {
    use entype::algebra::{U0, U1};

    pub fn f() {
        let _ = U0 - U1;
    }
}

/// A static difference that borrows, `2 - 3`, by `-` and by `nat_sub`: each
/// error is `StaticSub`'s or `NatSub`'s, not one of the bounds under it on the
/// digits, such as `StaticDec` for the borrow from a zero, which rustc 1.88
/// showed before those impls were `do_not_recommend`. The two are in separate
/// functions, as rustc 1.88 does not report the `nat_sub` error in a function
/// that already has the `-` one. The number of errors is left out: `-` gives
/// one, and `nat_sub` one on rustc 1.88 but three on nightly (at its argument,
/// one for the method's `NatSub` bound and one for its supertrait `Sub`, and
/// one at the call, for the type it returns, `Diff<U2, U3>`).
#[subcrate(
    ::entype,
    should_error = "cannot subtract `D3<Z>` from `D2<Z>`",
    should_error = "the right side must be at most the left, as in `U5 - U3`",
    should_not_error = "StaticDec",
    should_not_error = "StaticSubBorrow"
)]
mod fail_operator_sub_borrows {
    use entype::algebra::{NatSub, U2, U3};

    pub fn f() {
        let _ = U2 - U3;
    }

    pub fn g() {
        let _ = U2.nat_sub(U3);
    }
}

/// `-` on two labels is `NatSub` too: `a - b` is not proven to be at least
/// zero, whatever the values. Pinned as "cannot subtract", as
/// `fail_sub_not_proven` is: rustc 1.88 stops its notes before `NatSub`.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "cannot subtract",
    should_spanned = "-",
    error_count = 1
)]
mod fail_operator_sub_labels {
    use entype::entype;

    #[entype]
    pub fn f(x: usize, y: usize) {
        let a = entype!(x);
        let b = entype!(y);
        let _ = a - b;
    }
}

/// A label plus a caller's number, in a generic function with no bound for
/// it: the error is `NatAdd`'s, with its notes on generic code, which say
/// how to name the label and state the sum in the attribute's arguments.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "entype!(K @ v)",
    should_error = "#[entype(N + K)]",
    should_spanned = "+",
    error_count = 1
)]
mod fail_operator_label_plus_generic {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f<N: Nat>(n: N, v: usize) -> usize {
        let k = entype!(v);
        (k + n).value()
    }
}

/// A caller's number on the left: `N + k` needs `N: Add<..>`, and rustc
/// says so without reaching `NatAdd`, since nothing could implement `Add`
/// for a bare type parameter. Generic code bounds on `NatAdd` and calls the
/// method, or bounds on `core::ops::Add` as well.
#[subcrate(
    ::entype,
    should_error = "E0369",
    should_error = "cannot add",
    error_count = 1
)]
mod fail_operator_generic_without_bound {
    use entype::nat::Nat;

    pub fn f<N: Nat, M: Nat>(n: N, m: M) -> usize {
        (n + m).value()
    }
}

/// A number does not mix with a `usize`, which has no label: `*n + 1` is
/// the plain `usize` arithmetic. rustc 1.88 also reports the `NatAdd` bound,
/// so the count of errors is not pinned.
#[subcrate(::entype, should_error = "E0277", should_error = "is not a number")]
mod fail_operator_usize {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        let n = entype!(v);
        (n + 1usize).value()
    }
}

/// A 2×3 matrix takes 6 items, by type, and a range of 5 is refused.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0271",
    should_error = "expected `D6<Z>`, found `D5<Z>`"
)]
mod fail_shape_of_the_wrong_count {
    use entype::algebra::{U2, U3, U5, Z};
    use entype::iter::range;
    use entype_matrix::RowMajor;

    pub fn f() {
        let _ = RowMajor::shape(U2::default(), U3::default(), range(Z, U5::default()));
    }
}

/// A 2×3 matrix has 2 diagonal cells, by type, and 3 items are refused.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0271",
    should_error = "expected `D2<Z>`, found `D3<Z>`"
)]
mod fail_from_diag_of_the_wrong_count {
    use entype::algebra::{U2, U3, Z};
    use entype::iter::range;
    use entype_matrix::RowMajor;

    pub fn f() {
        let _ = RowMajor::from_diag(U2::default(), U3::default(), range(Z, U3::default()));
    }
}

/// Two labels are two unrelated numbers, so the smaller is not known.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0277",
    should_error = "cannot take the smaller of"
)]
mod fail_from_diag_of_unrelated_labels {
    use entype::algebra::Z;
    use entype::entype;
    use entype::iter::range;
    use entype_matrix::RowMajor;

    #[entype]
    pub fn f() {
        let r = entype!({ 2 });
        let c = entype!({ 3 });
        let _ = RowMajor::from_diag(r, c, range(Z, r));
    }
}

/// A 2×3 matrix collects 6 items, by type, and a range of 5 is refused.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0271",
    should_error = "expected `D5<Z>`, found `D6<Z>`"
)]
mod fail_collect_a_matrix_of_the_wrong_count {
    use entype::algebra::{U2, U3, U5, Z};
    use entype::iter::{FixedIterator, range};
    use entype_matrix::RowMajor;

    pub fn f() {
        let _: RowMajor<U2, U3, usize> = range(Z, U5::default()).collect();
    }
}

/// 2×3 is 6 cells and 2×2 is 4, by type, so the reshape is refused.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0271",
    should_error = "expected `D6<Z>`, found `D4<Z>`"
)]
mod fail_reshape_to_another_count {
    use entype::algebra::{U2, U3};
    use entype_matrix::RowMajor;

    pub fn f() {
        let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
        let _ = m.reshape(U2::default(), U2::default());
    }
}

/// A 2×3 matrix has rows 0 and 1, so row 2 is refused by type.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0277",
    should_error = "does not show that a number lies in `Z..D2<Z>`"
)]
mod fail_matrix_at_a_row_out_of_range {
    use entype::algebra::{U0, U2, U3};
    use entype_matrix::{MatrixExt, RowMajor};

    pub fn f(m: &RowMajor<U2, U3, i32>) -> i32 {
        *m.at(U2, U0)
    }
}

/// Indexing checks by type too: a 2×3 matrix has no column 3.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0277",
    should_error = "does not show that a number lies in `Z..D3<Z>`"
)]
mod fail_matrix_index_a_column_out_of_range {
    use entype::algebra::{U0, U2, U3};
    use entype_matrix::RowMajor;

    pub fn f(m: &RowMajor<U2, U3, i32>) -> i32 {
        m[(U0, U3)]
    }
}

/// Along the rows, both matrices need one number of columns by type: 3 and 2
/// differ.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0308",
    should_error = "expected `RowMajor<_, D3<Z>, i32>`, found `RowMajor<D1<Z>, D2<Z>, i32>`"
)]
mod fail_concatenate_rows_of_unequal_widths {
    use entype::algebra::{U1, U2, U3};
    use entype_matrix::{RowMajor, axis};

    pub fn f(a: RowMajor<U2, U3, i32>, b: RowMajor<U1, U2, i32>) {
        let _ = a.concatenate(axis::Rows, b);
    }
}

/// A row of a 2×3 matrix has 3 items, by type, and 2 are refused.
#[subcrate(
    ::entype,
    ::entype_matrix,
    should_error = "E0271",
    should_error = "expected `D3<Z>`, found `D2<Z>`"
)]
mod fail_push_row_of_the_wrong_length {
    use entype::algebra::{U2, U3};
    use entype_matrix::RowMajor;

    pub fn f(a: RowMajor<U2, U3, i32>) {
        let _ = a.push_row([1, 2]);
    }
}

/// A plain `usize` is no index of an array: it would need a check at run
/// time. The note says how to make the evidence on purpose.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "`{integer}` does not show that a number lies in `Z..D3<Z>`",
    should_error = "i.below(n)"
)]
mod fail_array_index_by_a_plain_usize {
    use entype::algebra::U3;
    use entype::array::Array;

    pub fn f(a: &Array<U3, i32>) -> i32 {
        a[0]
    }
}

/// A `&mut View` borrows the array mutably, as `&mut [T]` does.
#[subcrate(::entype, should_error = "E0502")]
mod fail_array_used_while_a_view_borrows_it {
    use entype::algebra::{U0, U3};
    use entype::array::Array;

    pub fn f(a: &mut Array<U3, i32>) -> i32 {
        let r = a.get_mut(..);
        let x = a[U0];
        r[U0] = 1;
        x
    }
}

/// `get(U6..)` on a view of 3 starts past the end, by type.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "cannot `get` by `std::ops::RangeFrom<D6<Z>>`"
)]
mod fail_get_from_past_the_end {
    use entype::algebra::{U3, U6};
    use entype::array::Array;

    pub fn f(a: &Array<U3, i32>) -> usize {
        a.get(U6..).len()
    }
}

/// `span(U3, U1)` ends before it starts: `1 - 3` is not a number.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "cannot subtract `D3<Z>`"
)]
mod fail_span_that_ends_before_it_starts {
    use entype::algebra::{U1, U3};
    use entype::array::{Array, span};

    pub fn f(a: &Array<U3, i32>) -> usize {
        a.get(span(U3, U1)).len()
    }
}

/// A Rust array longer than 1024 has no static number, so it is not an
/// `IntoFixedIterator`.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "the trait bound `[u8; 1025]: IntoFixedIterator` is not satisfied"
)]
mod fail_a_rust_array_longer_than_1024 {
    use entype::iter::IntoFixedIterator;

    pub fn f() {
        let _ = IntoFixedIterator::into_fixed_iter([0u8; 1025]);
    }
}

/// An `Array` moves out only into a Rust array of its own length.
#[subcrate(
    ::entype,
    should_error = "E0080",
    should_error = "the `Array`'s length is not the Rust array's"
)]
mod fail_into_std_of_another_length {
    use entype::algebra::U3;
    use entype::array::Array;

    pub fn f(a: Array<U3, i32>) -> Result<[i32; 2], Box<[i32]>> {
        a.into_std()
    }
}

/// A view borrows only as a Rust array of its own length.
#[subcrate(
    ::entype,
    should_error = "E0080",
    should_error = "the view's length is not the Rust array's"
)]
mod fail_as_std_of_another_length {
    use entype::algebra::U3;
    use entype::array::View;

    pub fn f(v: &View<U3, i32>) -> Result<&[i32; 4], &[i32]> {
        v.as_std()
    }
}

/// `swap` takes only indices the types put below the length.
#[subcrate(::entype, should_error = "E0277")]
mod fail_swap_past_the_end {
    use entype::algebra::{U0, U4};
    use entype::array::Array;

    pub fn f(a: &mut Array<U4, i32>) {
        a.swap(U0, U4);
    }
}

/// Other crates can name the storage of an `Array`, but cannot make one.
#[subcrate(::entype, should_error = "E0277", should_error = "Default")]
mod fail_storage_cannot_be_made_outside {
    use entype::algebra::U3;
    use entype::nat::Nat;

    fn storage<D: Nat>() -> D::Repr<u8>
    where
        D::Repr<u8>: Default,
    {
        Default::default()
    }

    pub fn f() {
        let _ = storage::<U3>();
    }
}

/// `entype!(v)` takes a `usize` or an iterator of exact size: a `u32` is
/// neither.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "`entype!` takes a `usize` or an iterator of exact size, not `u32`"
)]
mod fail_entype_of_a_u32 {
    use entype::entype;

    #[entype]
    pub fn f(x: u32) {
        let _n = entype!(x);
    }
}

/// An iterator with `filter` has no exact size, so `entype!` does not take
/// it.
#[subcrate(
    ::entype,
    should_error = "E0277",
    should_error = "`entype!` takes a `usize` or an iterator of exact size, not `Filter<",
    should_error = "can be collected into a `Vec` first"
)]
mod fail_entype_of_an_iterator_without_an_exact_size {
    use entype::entype;

    #[entype]
    pub fn f(v: Vec<u8>) {
        let _n = entype!(v.into_iter().filter(|b| *b > 0));
    }
}
