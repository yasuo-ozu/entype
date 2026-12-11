//! Arithmetic and comparison of numbers. The compiler works out the type of
//! each result.
//!
//! This module does not store elements. For that, see [`array`](crate::array).
//!
//! # Numerals
//!
//! Write a static number with the aliases [`U0`](type@U0) to
//! [`U64`](type@U64). For larger numbers, use [`Static!(n)`][static-macro],
//! which needs the `macros` feature.
//!
//! Compiler messages show the type behind an alias. That type writes the
//! number in base 8, lowest digit first:
//!
//! - [`Z`] is zero.
//! - `Dk<N>` is `8 * N + k`, for the digits [`D0`] to [`D7`].
//! - `D0<Z>` is not a number, so each number has exactly one type.
//!
//! For example, `U10` is `D2<D1<Z>>`, which is `8 * 1 + 2`.
//!
//! # Operators
//!
//! All numbers, static and labeled, take `+`, `*` and `-`. The crate
//! implements `core::ops::{Add, Mul, Sub}` for every number, with any number
//! on the right. The type of `a + b` is [`Sum<A, B>`](Sum), the `Output` of
//! `Add`. `a - b` compiles only where the types prove that the result is not
//! negative ([`NatSub`]).
//!
//! `U0` to `U64` are also constants, each of its own type. So `U3` is a value
//! as well as a type, as [`Z`] is. `max`, `min` and `div_ceil` are methods
//! ([`NatMax`], [`NatMin`], [`NatDivCeil`]).
//!
//! ```
//! use entype::algebra::{NatAdd, NatMax, Sum, U2, U3, U5};
//! use entype::nat::Nat;
//!
//! let five: U5 = U2 + U3; // checked at compile time
//! let _: U3 = five - U2;
//! let _: U3 = U2.max(U3);
//!
//! /// Generic code states the sum as a bound, and writes `+`.
//! fn sum<N: NatAdd<M>, M: Nat>(n: N, m: M) -> Sum<N, M> {
//!     n + m
//! }
//! assert_eq!(sum(U2, U3), five);
//! # #[cfg(feature = "macros")] {
//! #[entype::entype]
//! fn labeled(x: usize, y: usize) -> usize {
//!     let n = entype!(x);
//!     let m = entype!(y);
//!     let total = n * U2 + m; // a `Poly`, `2n + m`
//!     let back = total - m - n; // `n` again, by the types
//!     assert_eq!(sum(n, m), n + m);
//!     back.value() + *n + 1 // `*n` is a `usize`
//! }
//! assert_eq!(labeled(3, 4), 3 + 3 + 1);
//! # }
//! ```
//!
//! In generic code, the bound `N: NatAdd<M>` lets you write `n + m`.
//! [`NatAdd`] has `Add<M>` as a supertrait, and says that its `Output` is a
//! number. So the sum is a number too. You can call `(n + m).value()`, or put
//! the sum in a bound of its own, such as `Sum<N, M>: NatSub<M>` for
//! `n + m - m`. [`NatSub`] and [`NatMul`] do the same for `-` and `*`. Each
//! of these traits also has a method, `nat_add`, `nat_sub` or `nat_mul`. It
//! gives the same result as the operator.
//!
//! ```
//! use entype::algebra::{Diff, NatAdd, NatMul, NatSub, Prod, Sum, U2, U3, U5, U11};
//! use entype::nat::Nat;
//!
//! /// `2(n + m) - m`, for any two numbers.
//! fn chain<N, M: Nat>(n: N, m: M) -> Diff<Prod<Sum<N, M>, U2>, M>
//! where
//!     N: NatAdd<M>,
//!     Sum<N, M>: NatMul<U2>,
//!     Prod<Sum<N, M>, U2>: NatSub<M>,
//! {
//!     (n + m) * U2 - m
//! }
//! let _: U11 = chain(U3, U5);
//! ```
//!
//! In such a bound, do not write an operation on constants by hand, as in
//! `N: NatAdd<Sum<U1, U2>>`. That bound is an error, while `N: NatAdd<U3>`
//! works. The reason is that rustc checks what `NatAdd` implies (that the sum
//! is a number) against the bounds as written, before it works out
//! `Sum<U1, U2>`. So write the number instead:
//!
//! - as `U3`,
//! - as [`Static!(100)`][static-macro], or
//! - as [`Nat!(1 + 2)`][nat-macro].
//!
//! These macros work out each part made only of integers, and write the
//! digits of the result. So `N: NatAdd<Nat!(2 * 3)>` and `Nat!(N + 2 * 3)`
//! work. An operation on a type parameter, as `Sum<N, U1>` or `Nat!(N + 1)`,
//! works too, because rustc cannot work it out. The bounds that
//! [`#[entype]`][entype-attr] writes for labels also work.
//!
//! `Static!` and `Nat!` need the `macros` feature. Without it, a bound can
//! hold type parameters, and the integers up to 64, which are `U0` to `U64`
//! by name.
//!
//! In the same way, when a bound names the sum as a type parameter, as in
//! `N: NatAdd<M, Output = S>`, do not write the sum again beside it. Write
//! `S: NatMul<U2>`, not `Sum<N, M>: NatMul<U2>`.
//!
//! A number and a `usize` do not mix. `n + 1` does not compile, because a
//! `usize` has no label for the result to keep. `*n` is the number as a
//! `usize`, for plain `usize` arithmetic.
//!
//! `==`, `!=`, `<`, `>`, `<=` and `>=` compare two numbers by their values.
//! The numbers can have any two types, as in `n < m` or `n + m == U7`. A
//! number also compares with a `usize` on its right, as in `n == 5`. In
//! generic code, the bound `N: PartialOrd<M>` gives all six, and every two
//! numbers have it. With only `N: Nat`, compare the value, as in `*n == 5`.
//!
//! The answer is a `bool`, so the types learn nothing from it. For an answer
//! in the types, use [`same_as`](crate::poly::Poly::same_as) or
//! [`if_equal`](crate::scope::if_equal), which check two numbers, or
//! [`NatCmp`], which compares them in the types.
//!
//! A `usize` on the left, as in `5 == n`, does not compile. It would need
//! impls such as `PartialEq<U5>` for `usize`, and those would make
//! `x == y.into()` ambiguous, for a `usize` `x`, in every crate that uses
//! this one.
//!
//! ```
//! use entype::algebra::{U3, U4, U7};
//! use entype::nat::Nat;
//!
//! assert!(U3 < U4 && U3 + U4 == U7 && U4 != 3);
//!
//! fn at_least<N: Nat + PartialOrd<M>, M: Nat>(n: N, m: M) -> bool {
//!     n >= m
//! }
//! assert!(at_least(U4, U3));
//! ```
//!
//! There is no `+=`. A sum has a type of its own, which a variable of the
//! type of the left side cannot hold.
//!
//! # What a label is for
//!
//! A label keeps run-time numbers apart. Each number that `entype!` labels has
//! a type of its own. So if you mix up two of them, the code does not compile:
//!
//! ```compile_fail
//! use entype::algebra::Z;
//! use entype::entype;
//! use entype::iter::{FixedIterator, range};
//!
//! #[entype]
//! fn table(r: usize, c: usize) {
//!     let rows = entype!(r);
//!     let cols = entype!(c);
//!     range(Z, rows).zip_exact(range(Z, cols)); // error: `rows` is not `cols`
//! }
//! ```
//!
//! In this crate, each run-time number is made of labels:
//!
//! - [`entype!`][entype-attr] makes a label from a `usize`.
//! - Arithmetic on labeled numbers gives a
//!   [`Poly`](struct@crate::poly::Poly), a polynomial in their labels.
//! - A label alone is a `Poly` too.
//!
//! A plain `usize` has no label, and the arithmetic here does not take it.
//! Use [`#[entype]`][entype-attr] to label it.
//!
//! # Contexts
//!
//! A label has two parts:
//!
//! - Its context. `#[entype]` makes a context, a `Ctx`,
//!   for each run of a block that makes labels.
//! - Its index in that context.
//!
//! Each context has a key. The key comes from the place of the `#[entype]`
//! attribute and from how deep the block is. Keys put contexts in order. See
//! [`scope`](crate::scope) for the details.
//!
//! Arithmetic and comparison take numbers of two contexts when the order of
//! their keys is known. Then:
//!
//! - The result is a number of the context with the larger key.
//! - Its constant and coefficients may be numbers of the other context, each
//!   in its own type.
//!
//! Two contexts with the same key combine only if they are the same type.
//! Static numbers have no context, so they combine with numbers of any
//! context.
//!
//! ```
//! # #[cfg(feature = "macros")] {
//! use entype::algebra::U3;
//! use entype::entype;
//! use entype::nat::Nat;
//!
//! fn same_type<T>(_: T, _: T) {}
//!
//! #[entype]
//! fn two_contexts(r: usize, w: usize) -> usize {
//!     let rows = entype!(r);
//!     assert_eq!((rows + U3).value(), r + 3);
//!     {
//!         let width = entype!(w); // an inner block: its context has a larger key
//!         // A number of `width`'s context, with the constant `rows`.
//!         let sum = width + rows;
//!         assert_eq!(sum.value(), r + w);
//!         // No label of `width`'s context is left, so this has `rows`'s type.
//!         same_type(sum - width, rows);
//!     }
//!     rows.value()
//! }
//! assert_eq!(two_contexts(2, 5), 2);
//! # }
//! ```
//!
//! A context also holds a lifetime, the `'h` in
//! `Ctx<'h, K>`. Two contexts that differ only in this
//! lifetime do not combine, and the compiler reports a lifetime error. This
//! keeps the labels of two runs of one block apart.
//!
//! # A label is a promise
//!
//! Numbers with the same label hold the same value. Safe code cannot break
//! this promise:
//!
//! - [`entype!`][entype-attr] gives each `usize` it labels a new label. The
//!   label's context exists only in that run of its block.
//! - [`same_as`](crate::poly::Poly::same_as) gives a number the type of
//!   another number only if their values are equal.
//! - With the `serde` feature, a labeled number does not deserialize. An
//!   `Array` deserializes only if its length is a static number.
//! - An [`Array`][array-type] reads its length from its storage. The storage
//!   gets this length when the array is built, and it never changes.
//!
//! ```
//! # #[cfg(feature = "macros")] {
//! use entype::entype;
//!
//! #[entype]
//! fn square(r: usize, c: usize) -> bool {
//!     let rows = entype!(r);
//!     let cols = entype!(c);
//!     // If `cols` holds the same value as `rows`, it may take its label.
//!     cols.same_as(rows).is_some()
//! }
//! assert!(square(3, 3));
//! assert!(!square(3, 4));
//! # }
//! ```
//!
//! # The normal form
//!
//! Adding or multiplying labeled numbers gives a polynomial in their labels.
//! Each polynomial has one fixed layout, its normal form. In it, the label
//! with index `Ix` is variable number `Ix`. So equal polynomials have the same
//! type, however you write them. For example, `(A + 3) + B` and `3 + (B + A)`
//! are one type.
//!
//! The result is a static number when no label is left. Otherwise it is a
//! [`Poly`](struct@crate::poly::Poly). A label alone is a `Poly` too. So a
//! result that is one label has exactly that label's type: `A + 0`, `1 * A`
//! and `(A + B) - B` are all `A`.
//!
//! Subtraction also gives the normal form. It compiles only where the types
//! prove that the result is not negative. For that, the right side must be at
//! most the left side in every term. For example, `(A + B) - A` compiles and
//! is `B`.
//!
//! The results of these operations have no normal form, so they take static
//! numbers only:
//!
//! - division, rounded up: [`DivCeil`]
//! - byte counts: [`Bytes`]
//! - powers of two: [`Pow2`]
//! - their logarithm: [`Log2`]. It is exact, so it takes only a power of two.
//! - remainders: [`Mod8`], [`Mod32`] and [`Mod64`]
//!
//! Min and max take labeled numbers only where the types decide the
//! comparison, fully or in part. Then they return one of the two numbers.
//!
//! A comparison that the types decide only in part gives [`AtMost`] or
//! [`AtLeast`]. The rest of the answer is a run-time value.
//!
//! Each context numbers its labels from 0. A number of several contexts is a
//! polynomial in the labels of the context with the largest key. Its
//! coefficients are numbers of the other contexts, each in its own type. For
//! example, take `n` of a context with a smaller key, and `k` of a context
//! with a larger key. Then `n + k` has the constant `n` and the coefficient 1
//! for `k`.
//!
//! The rules above hold at each level. So equal polynomials still have one
//! type. And when no label of the larger key's context is left, the result
//! has the type of the number from the smaller key's context: `(n + k) - k`
//! is `n`.
//!
#![cfg_attr(feature = "alloc", doc = "[array-type]: crate::array::Array")]
#![cfg_attr(not(feature = "alloc"), doc = "[array-type]: crate::array")]
#![cfg_attr(feature = "macros", doc = "[entype-attr]: macro@crate::entype")]
#![cfg_attr(not(feature = "macros"), doc = "[entype-attr]: crate#features")]
#![cfg_attr(feature = "macros", doc = "[static-macro]: macro@crate::nat::Static")]
#![cfg_attr(not(feature = "macros"), doc = "[static-macro]: crate#features")]
#![cfg_attr(feature = "macros", doc = "[nat-macro]: macro@crate::nat::Nat")]
#![cfg_attr(not(feature = "macros"), doc = "[nat-macro]: crate#features")]

// Private: what a caller names is re-exported below, and the rest is machinery.
// `logic` and `form` are visible to the crate because `digits`, `nat`,
// `array` and `poly` build on their internals.
mod arith;
pub(crate) mod form;
pub(crate) mod logic;
mod subst;

pub use arith::{
    Diff, DivCeil, Log2, Max, Min, Mod8, Mod32, Mod64, NatDivCeil, NatLog2, NatMax, NatMin,
    NatMod8, NatMod32, NatMod64, NatPow2, NatSub, Pow2,
};
// For `digits`: a `D0` is a number only over a tail with a predecessor.
pub use crate::digits::{
    D0, D1, D2, D3, D4, D5, D6, D7, NatAdd, NatBytes, NatCmp, NatInc, NatMul, U0, U1, U2, U3, U4,
    U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, U16, U17, U18, U19, U20, U21, U22, U23, U24,
    U25, U26, U27, U28, U29, U30, U31, U32, U33, U34, U35, U36, U37, U38, U39, U40, U41, U42, U43,
    U44, U45, U46, U47, U48, U49, U50, U51, U52, U53, U54, U55, U56, U57, U58, U59, U60, U61, U62,
    U63, U64, Z,
};
pub(crate) use arith::StaticDec;
pub use form::{AtLeast, AtMost};
pub use logic::{IsAtLeast, IsEqual, IsGreater, IsNotEqual};
pub use subst::{NatSubst, Subst};

use crate::nat::{Nat, Static};
use crate::sealed;
use core::fmt::Debug;

// Static ⊕ static: each operation's per-digit table lives on the `Static*`
// trait for the reason given on `crate::digits::StaticAdd`. The operations a
// `Poly` also has (inc, `+`, `*`, `-`, min, max, and comparison below) have
// one impl per digit head over their table; the static-only ones (div_ceil,
// pow2, log2, mod) one blanket impl each. None overlaps the `Poly` impls —
// `Poly<Cx, T>` is a local type with no `Static*` impl, which rustc can see —
// nor anything else, since the tables are concrete-headed.

// One impl per digit, as for the operations below: a blanket impl would also
// be a candidate for every `Poly`.
macro_rules! static_unary {
    ($($(#[$attr:meta])* $digit:ty $(, $n:ident)?;)+) => {$(
        $(#[$attr])*
        impl<$($n)?> NatInc for $digit
        where
            $digit: crate::digits::StaticInc,
        {
            type Out = <$digit as crate::digits::StaticInc>::Out;
        }
    )+};
}
static_unary! {
    // The static tables are left out of the docs, where this bound on `Z`
    // alone would not hold.
    #[cfg(not(doc))]
    Z;
    crate::digits::D0<N>, N;
    crate::digits::D1<N>, N;
    crate::digits::D2<N>, N;
    crate::digits::D3<N>, N;
    crate::digits::D4<N>, N;
    crate::digits::D5<N>, N;
    crate::digits::D6<N>, N;
    crate::digits::D7<N>, N;
}

// `+`, `-` and `*` on numbers: `core::ops::{Add, Sub, Mul}`, which generic
// code bounds on through `NatAdd`, `NatSub` and `NatMul`. The orphan rule
// allows no impl for every number, so there is one per head of the left side:
// `Z` and each digit here, `Poly` in `poly.rs`. Each dispatches on the right
// side through a table with one impl per head (`$plus`, `$minus`, `$times`),
// so that no impl has a bare type parameter for `Self` and the compiler never
// weighs two impls for one goal. `Output` is the table's: the simplest number
// type that fits the result.
//
// The body computes the value and builds `Output` from it without checking,
// which is sound because both sides are numbers. The right side is by
// `R: Nat`. A static number on the left carries `$head: $kind`, as
// `D3<N>: Static`, since `D3<N>` is a number only for some `N`. `Poly<C, T>`
// is a number for every `T: Form`, which the impl already requires, so it
// carries no such bound. So this impl is the crate's own and its table picked
// `Output` from the two types (see `Nat`'s safety section). `Add` is public:
// another crate may implement `Add<TheirType>` for a number, but never with a
// number on the right, since every number type is this crate's (`Nat` is
// sealed by its private supertrait `Backing`) and none is fundamental. So code
// that trusts an `Add` impl's `Output` bounds on `NatAdd`, which requires `Nat`
// of both sides.
//
// `NatAdd`, `NatSub` and `NatMul` have one impl per head too, with the bounds
// of the operator impls, not one blanket impl over `Add` with
// `Output: Nat`. A blanket impl proves again, at each use of a
// bound such as `U3: NatAdd<U5>`, that the result is `Nat`, walking
// its digits. Here the table's `Out: Nat` gives that once, where
// the impl is checked. Measured in instructions of `cargo check` (December
// 2026): a bound proved for 32-bit static numbers costs 13% less, and for
// labeled numbers 21% less.
//
// The operators are not supertraits of `Nat*` traits that keep their own
// `Out`: a supertrait `Add<Rhs, Output = Self::Out>` makes rustc work out
// `<X as NatAdd<Y>>::Out` for each bound `X: NatAdd<Y>` while it is still
// reading the bounds, matched against the bounds as written, and a bound such
// as `Nat!(N + 1): NatMul<U2>` (whose `1` is `Static!(1)`) then fails with
// E0277 at the item. With `Sum<A, B>` as `Add`'s own `Output`, a bound names
// no second projection to equate.
//
// Such an `Out` with `Sum<A, B>` as `<A as NatAdd<B>>::Out` was measured too
// (December 2026). Bounds on sums then work, and a generic function checks
// faster: `Out: Nat` is not copied into each function's bounds, as the
// supertrait's `Output: Nat` is, with all of `Nat`'s supertraits. But each
// sum written in a type costs 4% (static) to 9% (labeled) more, since rustc
// also checks `Add`'s `Output` against `Out`, and an equation must say
// `Out = S`: `Output = S` fails with E0284.
macro_rules! operators {
    ($([$($g:tt)*] $head:ty $(: $kind:path)?, $plus:ident, $minus:ident, $times:ident, [$($on:tt)*];)+) => {$(
        impl<$($g)* R: $crate::nat::Nat> core::ops::Add<R> for $head
        where
            $($head: $kind,)?
            R: $crate::algebra::form::$plus<$($on)*>,
        {
            type Output = <R as $crate::algebra::form::$plus<$($on)*>>::Out;

            /// # Panics
            ///
            /// If the sum overflows `usize`, which only run-time numbers allow.
            #[inline]
            #[allow(unsafe_code)]
            fn add(self, rhs: R) -> Self::Output {
                let value = $crate::nat::Nat::value(self)
                    .checked_add($crate::nat::Nat::value(rhs))
                    .expect("the sum overflows usize");
                // SAFETY: both sides are numbers, so by `Nat`'s contract the
                // table's `Out` may hold their sum, and `value` is exact: it
                // did not wrap.
                unsafe { <Self::Output as $crate::nat::Nat>::from_number_unchecked(value) }
            }
        }
        impl<$($g)* R: $crate::nat::Nat> core::ops::Sub<R> for $head
        where
            $($head: $kind,)?
            R: $crate::algebra::form::$minus<$($on)*>,
        {
            type Output = <R as $crate::algebra::form::$minus<$($on)*>>::Out;

            #[inline]
            #[allow(unsafe_code)]
            fn sub(self, rhs: R) -> Self::Output {
                let (a, b) = ($crate::nat::Nat::value(self), $crate::nat::Nat::value(rhs));
                // The types prove `rhs <= self`, and values keep to their
                // labels (sums and products panic rather than wrap), so this
                // cannot go below zero. Debug builds check it anyway.
                debug_assert!(b <= a, "the types prove that rhs is at most self");
                // SAFETY: both sides are numbers, so by `Nat`'s contract the
                // table's `Out` may hold their difference.
                unsafe { <Self::Output as $crate::nat::Nat>::from_number_unchecked(a.wrapping_sub(b)) }
            }
        }
        impl<$($g)* R: $crate::nat::Nat> core::ops::Mul<R> for $head
        where
            $($head: $kind,)?
            R: $crate::algebra::form::$times<$($on)*>,
        {
            type Output = <R as $crate::algebra::form::$times<$($on)*>>::Out;

            /// # Panics
            ///
            /// If the product overflows `usize`, which only run-time numbers
            /// allow.
            #[inline]
            #[allow(unsafe_code)]
            fn mul(self, rhs: R) -> Self::Output {
                let value = $crate::nat::Nat::value(self)
                    .checked_mul($crate::nat::Nat::value(rhs))
                    .expect("the product overflows usize");
                // SAFETY: both sides are numbers, so by `Nat`'s contract the
                // table's `Out` may hold their product, and `value` is exact:
                // it did not wrap.
                unsafe { <Self::Output as $crate::nat::Nat>::from_number_unchecked(value) }
            }
        }
        impl<$($g)* R: $crate::nat::Nat> $crate::algebra::NatAdd<R> for $head
        where
            $($head: $kind,)?
            R: $crate::algebra::form::$plus<$($on)*>,
        {
        }
        // A difference that may go below zero fails here. `do_not_recommend`
        // has rustc report `NatSub` with its own message, not this impl's
        // tables (`form::StaticMinus`, `StaticSub`) and its source.
        #[diagnostic::do_not_recommend]
        impl<$($g)* R: $crate::nat::Nat> $crate::algebra::NatSub<R> for $head
        where
            $($head: $kind,)?
            R: $crate::algebra::form::$minus<$($on)*>,
        {
        }
        impl<$($g)* R: $crate::nat::Nat> $crate::algebra::NatMul<R> for $head
        where
            $($head: $kind,)?
            R: $crate::algebra::form::$times<$($on)*>,
        {
        }
    )+};
}
pub(crate) use operators;
operators! {
    [] Z: Static, StaticPlus, StaticMinus, StaticTimes, [Z];
    [N,] crate::digits::D0<N>: Static, StaticPlus, StaticMinus, StaticTimes, [crate::digits::D0<N>];
    [N,] crate::digits::D1<N>: Static, StaticPlus, StaticMinus, StaticTimes, [crate::digits::D1<N>];
    [N,] crate::digits::D2<N>: Static, StaticPlus, StaticMinus, StaticTimes, [crate::digits::D2<N>];
    [N,] crate::digits::D3<N>: Static, StaticPlus, StaticMinus, StaticTimes, [crate::digits::D3<N>];
    [N,] crate::digits::D4<N>: Static, StaticPlus, StaticMinus, StaticTimes, [crate::digits::D4<N>];
    [N,] crate::digits::D5<N>: Static, StaticPlus, StaticMinus, StaticTimes, [crate::digits::D5<N>];
    [N,] crate::digits::D6<N>: Static, StaticPlus, StaticMinus, StaticTimes, [crate::digits::D6<N>];
    [N,] crate::digits::D7<N>: Static, StaticPlus, StaticMinus, StaticTimes, [crate::digits::D7<N>];
}

// Min and max per left head too. The right side is static here, or a `Poly`
// in `poly.rs`: two impls per head, told apart by the right side's head.
macro_rules! static_minmax {
    ($($digit:ty $(, $n:ident)?;)+) => {$(
        // `do_not_recommend`: rustc reports `NatMin` or `NatMax` with its
        // own message, not these impls' bounds.
        #[diagnostic::do_not_recommend]
        impl<$($n,)? B: Static> NatMin<B> for $digit
        where
            $digit: crate::algebra::arith::StaticMin<B>,
        {
            type Out = <$digit as crate::algebra::arith::StaticMin<B>>::Out;
        }
        #[diagnostic::do_not_recommend]
        impl<$($n,)? B: Static> NatMax<B> for $digit
        where
            $digit: crate::algebra::arith::StaticMax<B>,
        {
            type Out = <$digit as crate::algebra::arith::StaticMax<B>>::Out;
        }
    )+};
}
static_minmax! {
    Z;
    crate::digits::D0<N>, N;
    crate::digits::D1<N>, N;
    crate::digits::D2<N>, N;
    crate::digits::D3<N>, N;
    crate::digits::D4<N>, N;
    crate::digits::D5<N>, N;
    crate::digits::D6<N>, N;
    crate::digits::D7<N>, N;
}

impl<A: crate::algebra::arith::StaticDivCeil<B>, B: Static> NatDivCeil<B> for A {
    type Out = A::Out;
}

impl<A: crate::algebra::arith::StaticPow2> NatPow2 for A {
    type Out = A::Out;
}

impl<A: crate::algebra::arith::StaticLog2> NatLog2 for A {
    type Out = A::Out;
}

impl<A: crate::algebra::arith::StaticMod8> NatMod8 for A {
    type Out = A::Out;
}

impl<A: crate::algebra::arith::StaticMod32> NatMod32 for A {
    type Out = A::Out;
}

impl<A: crate::algebra::arith::StaticMod64> NatMod64 for A {
    type Out = A::Out;
}

// Comparison is picked by the kind of each side, so that a goal with a
// labeled number on either side matches one impl only: the compiler then takes
// it without trying the others. A static number on the left has one impl per
// leading digit of the right side, and one each for a `Poly` and `Inf`, so a
// comparison of two static numbers goes straight to the digit table. (It used
// to ask the right side through a second trait, which cost each check two
// more steps: about 70k instructions, 3-10% of a comparison of 48 to 16 bits.)
// The impls that name `Z` read tables that doc builds leave out; each entry
// carries one `cfg`, `not(doc)` for those and the always-true `all()` for the
// rest, since a macro can't repeat a row's attributes inside its columns.
macro_rules! cmp_static {
    ($(#[$la:meta] [$($ga:tt)*] $a:ty),* $(,)?) => {$(
        cmp_static!(@row #[$la] [$($ga)*] $a;
            #[cfg(not(doc))] [] Z,
            #[cfg(all())] [N,] D0<N>, #[cfg(all())] [N,] D1<N>,
            #[cfg(all())] [N,] D2<N>, #[cfg(all())] [N,] D3<N>,
            #[cfg(all())] [N,] D4<N>, #[cfg(all())] [N,] D5<N>,
            #[cfg(all())] [N,] D6<N>, #[cfg(all())] [N,] D7<N>,
        );
        // A static number and a `Poly` share the `Poly`'s context, so they
        // compare as forms, with no goal that names the context.
        #[$la]
        impl<$($ga)* D, U: crate::algebra::form::Form> NatCmp<crate::poly::Poly<D, U>> for $a
        where
            $a: Static + crate::algebra::form::Lift,
            <$a as crate::algebra::form::Lift>::Out: crate::algebra::form::CmpForm<U>,
        {
            type Out = <<$a as crate::algebra::form::Lift>::Out as crate::algebra::form::CmpForm<U>>::Out;
        }
        // Every number is below `Inf`.
        #[$la]
        impl<$($ga)*> NatCmp<Inf> for $a
        where
            $a: Static,
        {
            type Out = Less;
        }
    )*};
    // The row's generics travel as one bracketed token: a macro can't repeat
    // them inside the columns.
    (@row #[$la:meta] $ga:tt $a:ty; $(#[$lb:meta] $gb:tt $b:ty),* $(,)?) => {$(
        cmp_static!(@pair #[$la] $ga $a; #[$lb] $gb $b);
    )*};
    (@pair #[$la:meta] [$($ga:tt)*] $a:ty; #[$lb:meta] [$($gb:tt)*] $b:ty) => {
        #[$la]
        #[$lb]
        impl<$($ga)* $($gb)*> NatCmp<$b> for $a
        where
            $a: Static + crate::digits::StaticCmp<$b>,
            $b: Static,
        {
            type Out = <$a as crate::digits::StaticCmp<$b>>::Out;
        }
    };
}
cmp_static! {
    #[cfg(not(doc))] [] Z,
    #[cfg(all())] [M,] D0<M>,
    #[cfg(all())] [M,] D1<M>,
    #[cfg(all())] [M,] D2<M>,
    #[cfg(all())] [M,] D3<M>,
    #[cfg(all())] [M,] D4<M>,
    #[cfg(all())] [M,] D5<M>,
    #[cfg(all())] [M,] D6<M>,
    #[cfg(all())] [M,] D7<M>,
}

impl<A: crate::digits::StaticBytes> NatBytes for A {
    type Bytes = A::Out;
}

// Anything touching a labeled number, a `Poly`, leaves the static tables and
// goes through `form`: both operands are lifted to a normal form, their
// contexts joined, the forms combined, and the result canonicalised back to
// whichever type spells it: a `Static` when everything cancelled, a `Poly`
// otherwise, which is a `Dynamic` when one label is left alone. Two contexts
// join when the order of their keys is known, and with one key only when they
// are one type; otherwise none of these impls applies. Division and byte
// counts have no normal form and stay static. The operator, or the trait's
// default method, computes the value and builds the result with
// `Nat::from_number_unchecked`, which trusts it.
//
// The impls are in `crate::poly`. A `Poly` on the left takes any right-hand
// side in one impl, rather than one impl per kind of number. With one impl to
// choose, the compiler reports the condition that failed, such as two
// different contexts, instead of only saying that no impl applies.

/// The type of `A + B`, which is `Add`'s `Output`. It is a labeled number if
/// `A` or `B` is one. See [`NatAdd`].
pub type Sum<A, B> = <A as core::ops::Add<B>>::Output;

/// The type of `A * B`, which is `Mul`'s `Output`. [`NatMul`] shows which type
/// that is.
pub type Prod<A, B> = <A as core::ops::Mul<B>>::Output;

/// The type of `A + 1`. It is a labeled number if `A` is one. See
/// [`NatInc`].
pub type Inc<A> = <A as NatInc>::Out;

/// The number of bytes that hold `A` bits: `A / 8`, rounded up. `A` must be a
/// static number.
pub type Bytes<A> = <A as NatBytes>::Bytes;

// ---------------------------------------------------------------------------
// Comparison.
// ---------------------------------------------------------------------------

/// The result of comparing two numbers, as a type.
///
/// The result is one of these types:
///
/// - [`Less`], [`Equal`] or [`Greater`] when the types decide the answer.
/// - [`AtMost`] or [`AtLeast`] when the types decide part of it.
/// - [`core::cmp::Ordering`] when only the run-time values decide it.
///
/// Other crates cannot implement this trait. It has the same name as
/// `core::cmp::Ordering`. Where you need both, write the full path of one.
pub trait Ordering: sealed::Sealed + Copy + Debug + 'static {
    /// The answer, if the type fixes it. Otherwise `None`.
    const ORDERING: Option<core::cmp::Ordering>;

    /// Makes a value of this type from `ordering`. Returns `None` if this
    /// type rules `ordering` out.
    fn from_ordering(ordering: core::cmp::Ordering) -> Option<Self>;

    /// Returns the answer as a [`core::cmp::Ordering`].
    fn get(self) -> core::cmp::Ordering;
}

/// The comparison result for `A < B`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Less;

/// The comparison result for `A == B`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Equal;

/// The comparison result for `A > B`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Greater;

impl sealed::Sealed for Less {}
impl sealed::Sealed for Equal {}
impl sealed::Sealed for Greater {}

impl Ordering for Less {
    const ORDERING: Option<core::cmp::Ordering> = Some(core::cmp::Ordering::Less);

    fn from_ordering(ordering: core::cmp::Ordering) -> Option<Self> {
        (ordering == core::cmp::Ordering::Less).then_some(Less)
    }

    fn get(self) -> core::cmp::Ordering {
        core::cmp::Ordering::Less
    }
}

impl Ordering for Equal {
    const ORDERING: Option<core::cmp::Ordering> = Some(core::cmp::Ordering::Equal);

    fn from_ordering(ordering: core::cmp::Ordering) -> Option<Self> {
        (ordering == core::cmp::Ordering::Equal).then_some(Equal)
    }

    fn get(self) -> core::cmp::Ordering {
        core::cmp::Ordering::Equal
    }
}

impl Ordering for Greater {
    const ORDERING: Option<core::cmp::Ordering> = Some(core::cmp::Ordering::Greater);

    fn from_ordering(ordering: core::cmp::Ordering) -> Option<Self> {
        (ordering == core::cmp::Ordering::Greater).then_some(Greater)
    }

    fn get(self) -> core::cmp::Ordering {
        core::cmp::Ordering::Greater
    }
}

/// A comparison that only the run-time values decide.
impl sealed::Sealed for core::cmp::Ordering {}

impl Ordering for core::cmp::Ordering {
    const ORDERING: Option<core::cmp::Ordering> = None;

    fn from_ordering(ordering: core::cmp::Ordering) -> Option<Self> {
        Some(ordering)
    }

    fn get(self) -> core::cmp::Ordering {
        self
    }
}

/// The comparison results that mean "less than".
///
/// As a bound, `Compare<A, B>: IsLess` holds only where the types prove
/// `A < B`. [`Less`] implements it.
pub trait IsLess: Ordering {}

impl IsLess for Less {}

/// The comparison results that mean "less than or equal".
///
/// As a bound, `Compare<A, B>: IsAtMost` holds only where the types prove
/// `A <= B`. [`Less`], [`Equal`] and [`AtMost`] implement it.
pub trait IsAtMost: Ordering {}

impl IsAtMost for Less {}
impl IsAtMost for Equal {}

/// The result of comparing `A` with `B`, as a type. See [`NatCmp`] and
/// [`Ordering`].
pub type Compare<A, B> = <A as NatCmp<B>>::Out;

/// A bound above every number. For every number `N`, `N < Inf`.
///
/// `Inf` is not a number, so it has no [`value`](crate::nat::Nat::value). Use
/// it where a bound is expected. For example, a
/// [`Within<LB, Inf>`](crate::proof::Within) shows that a number is at least
/// `LB`, with no upper bound. [`Compare<N, Inf>`](Compare) is [`Less`].
///
/// ```
/// use entype::algebra::{Compare, Inf, Less, U64};
///
/// let _: Compare<U64, Inf> = Less;
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Inf;

// Every number is below `Inf`: `NatCmp<Inf>` is implemented by `cmp_static!`
// for static numbers and by `CmpPolyLhs` for a `Poly`.

// For the sealed proof traits, which take `Inf` as a bound.
impl sealed::Sealed for Inf {}
