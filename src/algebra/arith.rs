// Extended type-level arithmetic.
//
// `digits` lays the groundwork: the canonical base-eight `Static` and the
// primitive operations that recurse on a digit (`StaticInc`, `StaticAdd`,
// `StaticMul`, `StaticCmp`, `PlaceDigit`); `nat` adds the `Nat` that unifies a
// static number with a runtime `Poly`. This module adds decrement, subtraction,
// min/max and ceiling division, accepting a `Poly` wherever a runtime
// counterpart makes sense. Only the `Nat*` traits and their aliases are public;
// the `Static*` tables behind them are re-exported nowhere.
//
// Every such trait follows the coherence pattern already established for
// `NatAdd` and friends: per-digit impls on a `Static*` table, lifted to the
// user-facing trait by one impl per head of the left side (`NatAdd`,
// `NatSub`, `NatMul`) or by one blanket impl, a `Poly`-on-the-left impl
// accepting any `Nat` on the right, and a `Static`-on-the-left impl
// accepting `Poly` on the right. The three never overlap because
// `Poly` does not implement `Static` and `Static` is sealed.
//
// The recurring hazard is canonicity. `StaticAdd` and `StaticMul` never need
// to worry about producing a leading-zero `D0<Z>`, because a sum or product
// of canonical numbers only grows. Subtraction is different: it is the one
// operation that can cancel the high digits away to nothing, so no step here
// that can land on a zero result digit names `D0` directly. Each goes through
// `PlaceDigit`, which builds a computed digit over the tail it belongs to
// and collapses `D0<Z>` to `Z` in the one impl that covers a zero digit over
// an empty tail — a single place to be right, rather than a condition every
// caller has to remember.
//
// Placing rather than naming is what makes a computed digit expressible at
// all, which matters more at this radix than at two: a borrow makes
// `StaticSub`'s result digit the outcome of a comparison rather than a
// constant. Division builds on subtraction and inherits the same care.

use crate::algebra::*;
// Private: the `Static*` tables are machinery, not part of the surface.
use crate::digits::*;

/// A static comparison, as the digit tables give it.
type SCmp<A, B> = <A as StaticCmp<B>>::Out;

// ---------------------------------------------------------------------------
// Decrement.
// ---------------------------------------------------------------------------

/// Subtracts one. Has no impl for zero.
pub trait StaticDec: Static {
    /// `Self - 1`.
    type Out: Static;
}

// Lowering a nonzero digit is the whole operation; `PlaceDigit` collapses
// a resulting `D0<Z>` back to `Z`. Digit 0 borrows from the tail, which is
// nonzero because `D0<Z>` is not a number, so the recursion terminates.
impl<N: Static> StaticDec for D1<N>
where
    Z: PlaceDigit<N>,
{
    type Out = <Z as PlaceDigit<N>>::Out;
}

impl<N: Static> StaticDec for D2<N>
where
    D1<Z>: PlaceDigit<N>,
{
    type Out = <D1<Z> as PlaceDigit<N>>::Out;
}

impl<N: Static> StaticDec for D3<N>
where
    D2<Z>: PlaceDigit<N>,
{
    type Out = <D2<Z> as PlaceDigit<N>>::Out;
}

impl<N: Static> StaticDec for D4<N>
where
    D3<Z>: PlaceDigit<N>,
{
    type Out = <D3<Z> as PlaceDigit<N>>::Out;
}

impl<N: Static> StaticDec for D5<N>
where
    D4<Z>: PlaceDigit<N>,
{
    type Out = <D4<Z> as PlaceDigit<N>>::Out;
}

impl<N: Static> StaticDec for D6<N>
where
    D5<Z>: PlaceDigit<N>,
{
    type Out = <D5<Z> as PlaceDigit<N>>::Out;
}

impl<N: Static> StaticDec for D7<N>
where
    D6<Z>: PlaceDigit<N>,
{
    type Out = <D6<Z> as PlaceDigit<N>>::Out;
}

impl<N: StaticDec> StaticDec for D0<N>
where
    D0<N>: Static,
{
    type Out = D7<<N as StaticDec>::Out>;
}

// ---------------------------------------------------------------------------
// Subtraction.
// ---------------------------------------------------------------------------

/// Subtracts a number from another, where the types prove that the result is
/// not negative. In generic code, this is the bound that gives `-`.
///
/// `N: NatSub<M>` says three things: `N` and `M` are numbers, `N - M` exists
/// (through `core::ops::Sub`), and the result is a number too.
/// [`NatAdd`](crate::algebra::NatAdd) does the same for `+`. The type of the
/// result is [`Diff<N, M>`](Diff), the `Output` of `Sub`.
///
/// For two static numbers, the right side must be at most the left side.
/// Otherwise the code does not compile. With a labeled number, a
/// [`Poly`](struct@crate::poly::Poly), the right side must be at most the left
/// side in every term of [the normal form](crate::algebra#the-normal-form).
/// For `a` and `b`, two labels of one context:
///
/// | Difference | `Diff<A, B>` |
/// |---|---|
/// | `(a + b) - a` | `b`'s type |
/// | `(a + 3) - 2` | a `Poly`, `a + 1` |
/// | `(a + 3) - a` | `U3` |
/// | `a - a` | `U0` |
/// | `a - b`, `a - 1`, `3 - a` | does not compile |
///
/// The types do not know the values. So a label stands for any number, zero
/// too. This has three results:
///
/// - `a - b` does not compile, even when `a` holds more than `b`.
/// - A label alone can subtract only `U0` and itself.
/// - The value cannot go below zero. A difference with no negative term is
///   at least zero, whatever the labels hold.
///
/// For other differences, subtract the [`value`](Nat::value)s as `usize`.
///
/// ```
/// # #[cfg(feature = "macros")] {
/// use entype::algebra::{U0, U3};
/// use entype::entype;
/// use entype::nat::Nat;
///
/// #[entype]
/// fn difference(x: usize, y: usize) -> usize {
///     let a = entype!(x);
///     let b = entype!(y);
///     let _: U0 = a - a;
///     let _: U3 = (a + U3) - a;
///     assert_eq!((a + b - b).value(), x); // the type is `a`'s
///     // `a - b` does not compile, even where `x >= y`:
///     a.value() - b.value()
/// }
/// assert_eq!(difference(5, 2), 3);
/// # }
/// ```
#[diagnostic::on_unimplemented(
    message = "cannot subtract `{Rhs}` from the number `{Self}`",
    label = "`{Self} - {Rhs}` is not proven to be at least zero",
    note = "the right side must be at most the left in every term, as in `(A + B) - A`; subtract the `value()`s for a plain `usize`",
    note = "labeled numbers combine when the order of their contexts' keys is known here; two contexts with one key combine only when they are one type",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N - K)]`"
)]
pub trait NatSub<Rhs: Nat>: Nat + core::ops::Sub<Rhs, Output: Nat> {
    /// Returns `self - rhs`: the method for `-`.
    #[inline]
    fn nat_sub(self, rhs: Rhs) -> Diff<Self, Rhs> {
        self - rhs
    }
}

/// [`NatSub`] for static numbers only. Has no impl when `Rhs > Self`.
///
/// A result digit that may be zero goes through [`PlaceDigit`], so a leading
/// zero (`D0<Z>`) is never produced.
// A static difference that does not compile shows this bound, also through `-`
// and `NatSub::nat_sub`: its impls below, and those of `StaticSubBorrow`, are
// `do_not_recommend`, so rustc reports this bound rather than the digits'
// bounds under it (rustc 1.88 reported `Z: StaticDec`, the borrow from a zero).
// Older compilers report it in place of `NatSub` in generic code too, so the
// note names `NatSub`.
#[diagnostic::on_unimplemented(
    message = "cannot subtract `{Rhs}` from `{Self}`",
    label = "`{Self} - {Rhs}` is not proven to be at least zero",
    note = "the right side must be at most the left, as in `U5 - U3`",
    note = "in generic code, the bound is `NatSub`, such as `N: NatSub<U1>`"
)]
pub trait StaticSub<Rhs: Static>: Static {
    /// `Self - Rhs`.
    type Out: Static;
}

/// `Self - Rhs - 1`: subtraction with a borrow, used by [`StaticSub`]. Has no
/// impl unless `Self > Rhs`.
pub trait StaticSubBorrow<Rhs: Static>: Static {
    /// `Self - Rhs - 1`.
    type Out: Static;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<N: Static> StaticSub<Z> for N {
    type Out = N;
}

// Owing one with nothing left to subtract is exactly a decrement.
#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<N: StaticDec> StaticSubBorrow<Z> for N {
    type Out = <N as StaticDec>::Out;
}

// Digit pairs. A negative difference propagates the borrow, and
// `PlaceDigit` keeps a zero result digit from becoming a leading zero.
#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D0<B>> for D0<A>
where
    D0<A>: Static,
    D0<B>: Static,
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D0<B>> for D0<A>
where
    D0<A>: Static,
    D0<B>: Static,
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D1<B>> for D0<A>
where
    D0<A>: Static,
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D1<B>> for D0<A>
where
    D0<A>: Static,
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D2<B>> for D0<A>
where
    D0<A>: Static,
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D2<B>> for D0<A>
where
    D0<A>: Static,
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D3<B>> for D0<A>
where
    D0<A>: Static,
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D3<B>> for D0<A>
where
    D0<A>: Static,
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D4<B>> for D0<A>
where
    D0<A>: Static,
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D4<B>> for D0<A>
where
    D0<A>: Static,
    D3<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D5<B>> for D0<A>
where
    D0<A>: Static,
    D3<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D5<B>> for D0<A>
where
    D0<A>: Static,
    D2<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D6<B>> for D0<A>
where
    D0<A>: Static,
    D2<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D6<B>> for D0<A>
where
    D0<A>: Static,
    D1<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D7<B>> for D0<A>
where
    D0<A>: Static,
    D1<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D7<B>> for D0<A>
where
    D0<A>: Static,
    Z: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D0<B>> for D1<A>
where
    D0<B>: Static,
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D0<B>> for D1<A>
where
    D0<B>: Static,
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D1<B>> for D1<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D1<B>> for D1<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D2<B>> for D1<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D2<B>> for D1<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D3<B>> for D1<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D3<B>> for D1<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D4<B>> for D1<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D4<B>> for D1<A>
where
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D5<B>> for D1<A>
where
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D5<B>> for D1<A>
where
    D3<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D6<B>> for D1<A>
where
    D3<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D6<B>> for D1<A>
where
    D2<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D7<B>> for D1<A>
where
    D2<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D7<B>> for D1<A>
where
    D1<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D0<B>> for D2<A>
where
    D0<B>: Static,
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D0<B>> for D2<A>
where
    D0<B>: Static,
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D1<B>> for D2<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D1<B>> for D2<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D2<B>> for D2<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D2<B>> for D2<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D3<B>> for D2<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D3<B>> for D2<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D4<B>> for D2<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D4<B>> for D2<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D5<B>> for D2<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D5<B>> for D2<A>
where
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D6<B>> for D2<A>
where
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D6<B>> for D2<A>
where
    D3<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D7<B>> for D2<A>
where
    D3<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D7<B>> for D2<A>
where
    D2<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D0<B>> for D3<A>
where
    D0<B>: Static,
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D0<B>> for D3<A>
where
    D0<B>: Static,
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D1<B>> for D3<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D1<B>> for D3<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D2<B>> for D3<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D2<B>> for D3<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D3<B>> for D3<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D3<B>> for D3<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D4<B>> for D3<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D4<B>> for D3<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D5<B>> for D3<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D5<B>> for D3<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D6<B>> for D3<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D6<B>> for D3<A>
where
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D7<B>> for D3<A>
where
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D7<B>> for D3<A>
where
    D3<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D0<B>> for D4<A>
where
    D0<B>: Static,
    D4<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D0<B>> for D4<A>
where
    D0<B>: Static,
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D1<B>> for D4<A>
where
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D1<B>> for D4<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D2<B>> for D4<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D2<B>> for D4<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D3<B>> for D4<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D3<B>> for D4<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D4<B>> for D4<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D4<B>> for D4<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D5<B>> for D4<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D5<B>> for D4<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D6<B>> for D4<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D6<B>> for D4<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D7<B>> for D4<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D7<B>> for D4<A>
where
    D4<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D0<B>> for D5<A>
where
    D0<B>: Static,
    D5<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D0<B>> for D5<A>
where
    D0<B>: Static,
    D4<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D1<B>> for D5<A>
where
    D4<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D1<B>> for D5<A>
where
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D2<B>> for D5<A>
where
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D2<B>> for D5<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D3<B>> for D5<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D3<B>> for D5<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D4<B>> for D5<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D4<B>> for D5<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D5<B>> for D5<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D5<B>> for D5<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D6<B>> for D5<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D6<B>> for D5<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D7<B>> for D5<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D7<B>> for D5<A>
where
    D5<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D0<B>> for D6<A>
where
    D0<B>: Static,
    D6<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D0<B>> for D6<A>
where
    D0<B>: Static,
    D5<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D1<B>> for D6<A>
where
    D5<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D1<B>> for D6<A>
where
    D4<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D2<B>> for D6<A>
where
    D4<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D2<B>> for D6<A>
where
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D3<B>> for D6<A>
where
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D3<B>> for D6<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D4<B>> for D6<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D4<B>> for D6<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D5<B>> for D6<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D5<B>> for D6<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D6<B>> for D6<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D6<B>> for D6<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSub<D7<B>> for D6<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D7<B>> for D6<A>
where
    D6<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D0<B>> for D7<A>
where
    D0<B>: Static,
    D7<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D0<B>> for D7<A>
where
    D0<B>: Static,
    D6<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D1<B>> for D7<A>
where
    D6<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D6<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D1<B>> for D7<A>
where
    D5<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D2<B>> for D7<A>
where
    D5<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D5<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D2<B>> for D7<A>
where
    D4<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D3<B>> for D7<A>
where
    D4<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D4<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D3<B>> for D7<A>
where
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D4<B>> for D7<A>
where
    D3<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D3<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D4<B>> for D7<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D5<B>> for D7<A>
where
    D2<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D2<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D5<B>> for D7<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D6<B>> for D7<A>
where
    D1<Z>: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <D1<Z> as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSubBorrow<D6<B>> for D7<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSub<B>, B: Static> StaticSub<D7<B>> for D7<A>
where
    Z: PlaceDigit<<A as StaticSub<B>>::Out>,
{
    type Out = <Z as PlaceDigit<<A as StaticSub<B>>::Out>>::Out;
}

#[cfg(not(doc))]
#[diagnostic::do_not_recommend]
impl<A: StaticSubBorrow<B>, B: Static> StaticSubBorrow<D7<B>> for D7<A>
where
    D7<Z>: PlaceDigit<<A as StaticSubBorrow<B>>::Out>,
{
    type Out = <D7<Z> as PlaceDigit<<A as StaticSubBorrow<B>>::Out>>::Out;
}

// A difference with a labeled number, a `Poly`, on the left goes through the
// normal form, like a sum, in these steps:
//
// 1. `JoinContext`: both numbers have the same context, the right side is
//    static, or the contexts' keys differ, and the number of the one with the
//    smaller key is then a constant.
// 2. `Lift`: each side becomes its form. The label `Dynamic<Cx, I>` is
//    `[Z, [0, .., 0, 1]]`, with the 1 at slot `I` of the degree-1 block.
// 3. `SubN`: the forms are subtracted entry by entry, each entry through
//    `StaticSub`, which has no impl when the right entry is larger. A shorter
//    list on the left minus a longer one has no impl either. Then `Trim`.
// 4. `Canon`: the trimmed form is spelled as the simplest type in the shared
//    context.
//
// So `a - a` is `[Z, [Z]]`, trimmed to `CNil`, which is `U0`. With `a` at slot
// 0 and `b` at slot 1, `a - b` needs `CNil - [U1]` and `b - a` needs `Z - U1`,
// so neither compiles. The trait's default method computes the value. The
// impl is in `crate::poly`.
//
// There is no impl with a static number on the left and a `Poly` on the
// right: a label's term would go negative.

/// The type of `A - B`, which is `Sub`'s `Output`. It exists only where the
/// types prove that `A - B` is not negative. See [`NatSub`].
pub type Diff<A, B> = <A as core::ops::Sub<B>>::Output;

// ---------------------------------------------------------------------------
// Min and max.
// ---------------------------------------------------------------------------

/// Picks the smaller of `A` and `B`, given how they compared.
pub trait PickMin<A: Static, B: Static>: Ordering {
    /// `A` or `B`, whichever is not larger.
    type Out: Static;
}

#[cfg(not(doc))]
impl<A: Static, B: Static> PickMin<A, B> for Less {
    type Out = A;
}

#[cfg(not(doc))]
impl<A: Static, B: Static> PickMin<A, B> for Equal {
    type Out = A;
}

#[cfg(not(doc))]
impl<A: Static, B: Static> PickMin<A, B> for Greater {
    type Out = B;
}

/// Picks the larger of `A` and `B`, given how they compared.
pub trait PickMax<A: Static, B: Static>: Ordering {
    /// `A` or `B`, whichever is not smaller.
    type Out: Static;
}

#[cfg(not(doc))]
impl<A: Static, B: Static> PickMax<A, B> for Less {
    type Out = B;
}

#[cfg(not(doc))]
impl<A: Static, B: Static> PickMax<A, B> for Equal {
    type Out = A;
}

#[cfg(not(doc))]
impl<A: Static, B: Static> PickMax<A, B> for Greater {
    type Out = A;
}

/// Picks the smaller of two numbers.
///
/// With a labeled number, it works only where the types decide the
/// comparison, fully or in part. The result has the type of the number it
/// picks.
#[diagnostic::on_unimplemented(
    message = "cannot take the smaller of `{Self}` and `{Rhs}`",
    label = "`min` is not defined for these types",
    note = "with a labeled number, `min` works only where the types decide which number is smaller",
    note = "in generic code, state it as a bound, such as `N: NatMin<U3>`, or in the arguments of `#[entype]`, as `#[entype(min(N, M))]`"
)]
pub trait NatMin<Rhs: Nat>: Nat {
    /// The type of `min(Self, Rhs)`: the type of the smaller number.
    type Out: Nat;

    /// Returns the smaller value.
    #[allow(unsafe_code)]
    fn min(self, rhs: Rhs) -> Self::Out {
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the minimum.
        unsafe {
            <Self::Out as crate::nat::Nat>::from_number_unchecked(self.value().min(rhs.value()))
        }
    }
}

/// [`NatMin`] for static numbers only.
pub trait StaticMin<Rhs: Static>: Static {
    /// `min(Self, Rhs)`.
    type Out: Static;
}

#[cfg(not(doc))]
impl<A: StaticCmp<B>, B: Static> StaticMin<B> for A
where
    SCmp<A, B>: PickMin<A, B>,
{
    type Out = <SCmp<A, B> as PickMin<A, B>>::Out;
}

/// Picks the larger of two numbers.
///
/// With a labeled number, it works only where the types decide the
/// comparison, fully or in part. The result has the type of the number it
/// picks.
#[diagnostic::on_unimplemented(
    message = "cannot take the larger of `{Self}` and `{Rhs}`",
    label = "`max` is not defined for these types",
    note = "with a labeled number, `max` works only where the types decide which number is larger",
    note = "in generic code, state it as a bound, such as `N: NatMax<U3>`, or in the arguments of `#[entype]`, as `#[entype(max(N, M))]`"
)]
pub trait NatMax<Rhs: Nat>: Nat {
    /// The type of `max(Self, Rhs)`: the type of the larger number.
    type Out: Nat;

    /// Returns the larger value.
    #[allow(unsafe_code)]
    fn max(self, rhs: Rhs) -> Self::Out {
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the maximum.
        unsafe {
            <Self::Out as crate::nat::Nat>::from_number_unchecked(self.value().max(rhs.value()))
        }
    }
}

/// [`NatMax`] for static numbers only.
pub trait StaticMax<Rhs: Static>: Static {
    /// `max(Self, Rhs)`.
    type Out: Static;
}

#[cfg(not(doc))]
impl<A: StaticCmp<B>, B: Static> StaticMax<B> for A
where
    SCmp<A, B>: PickMax<A, B>,
{
    type Out = <SCmp<A, B> as PickMax<A, B>>::Out;
}

/// The type of `min(A, B)`: the type of the smaller number. See [`NatMin`].
pub type Min<A, B> = <A as NatMin<B>>::Out;

/// The type of `max(A, B)`: the type of the larger number. See [`NatMax`].
pub type Max<A, B> = <A as NatMax<B>>::Out;

// ---------------------------------------------------------------------------
// Division.
// ---------------------------------------------------------------------------

/// Divides by `D` when the quotient is known to be below eight.
///
/// Subtracts `D` up to seven times. The steps ([`SmallSub0`] to [`SmallSub7`])
/// are unrolled on purpose: a recursive version makes rustdoc loop forever.
/// A quotient of eight has no impl.
pub trait SmallDiv<D: Static>: Static {
    /// The quotient, below eight.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: SmallSub0<D>, D: Static> SmallDiv<D> for T {
    type Q = <T as SmallSub0<D>>::Q;
    type Rm = <T as SmallSub0<D>>::Rm;
}

/// Step 0 of [`SmallDiv`], before any subtraction.
pub trait SmallSub0<D: Static>: Static {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: StaticCmp<D>, D: Static> SmallSub0<D> for T
where
    SCmp<T, D>: SmallRung0<T, D>,
{
    type Q = <SCmp<T, D> as SmallRung0<T, D>>::Q;
    type Rm = <SCmp<T, D> as SmallRung0<T, D>>::Rm;
}

/// Finishes step 0 of [`SmallDiv`], by how the value compares with `D`.
pub trait SmallRung0<T: Static, D: Static>: Ordering {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: Static, D: Static> SmallRung0<T, D> for Less {
    type Q = U0;
    type Rm = T;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung0<T, D> for Equal
where
    <T as StaticSub<D>>::Out: SmallSub1<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub1<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub1<D>>::Rm;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung0<T, D> for Greater
where
    <T as StaticSub<D>>::Out: SmallSub1<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub1<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub1<D>>::Rm;
}

/// Step 1 of [`SmallDiv`], after subtracting `D` once.
pub trait SmallSub1<D: Static>: Static {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: StaticCmp<D>, D: Static> SmallSub1<D> for T
where
    SCmp<T, D>: SmallRung1<T, D>,
{
    type Q = <SCmp<T, D> as SmallRung1<T, D>>::Q;
    type Rm = <SCmp<T, D> as SmallRung1<T, D>>::Rm;
}

/// Finishes step 1 of [`SmallDiv`], by how the value compares with `D`.
pub trait SmallRung1<T: Static, D: Static>: Ordering {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: Static, D: Static> SmallRung1<T, D> for Less {
    type Q = U1;
    type Rm = T;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung1<T, D> for Equal
where
    <T as StaticSub<D>>::Out: SmallSub2<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub2<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub2<D>>::Rm;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung1<T, D> for Greater
where
    <T as StaticSub<D>>::Out: SmallSub2<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub2<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub2<D>>::Rm;
}

/// Step 2 of [`SmallDiv`], after subtracting `D` 2 times.
pub trait SmallSub2<D: Static>: Static {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: StaticCmp<D>, D: Static> SmallSub2<D> for T
where
    SCmp<T, D>: SmallRung2<T, D>,
{
    type Q = <SCmp<T, D> as SmallRung2<T, D>>::Q;
    type Rm = <SCmp<T, D> as SmallRung2<T, D>>::Rm;
}

/// Finishes step 2 of [`SmallDiv`], by how the value compares with `D`.
pub trait SmallRung2<T: Static, D: Static>: Ordering {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: Static, D: Static> SmallRung2<T, D> for Less {
    type Q = U2;
    type Rm = T;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung2<T, D> for Equal
where
    <T as StaticSub<D>>::Out: SmallSub3<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub3<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub3<D>>::Rm;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung2<T, D> for Greater
where
    <T as StaticSub<D>>::Out: SmallSub3<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub3<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub3<D>>::Rm;
}

/// Step 3 of [`SmallDiv`], after subtracting `D` 3 times.
pub trait SmallSub3<D: Static>: Static {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: StaticCmp<D>, D: Static> SmallSub3<D> for T
where
    SCmp<T, D>: SmallRung3<T, D>,
{
    type Q = <SCmp<T, D> as SmallRung3<T, D>>::Q;
    type Rm = <SCmp<T, D> as SmallRung3<T, D>>::Rm;
}

/// Finishes step 3 of [`SmallDiv`], by how the value compares with `D`.
pub trait SmallRung3<T: Static, D: Static>: Ordering {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: Static, D: Static> SmallRung3<T, D> for Less {
    type Q = U3;
    type Rm = T;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung3<T, D> for Equal
where
    <T as StaticSub<D>>::Out: SmallSub4<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub4<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub4<D>>::Rm;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung3<T, D> for Greater
where
    <T as StaticSub<D>>::Out: SmallSub4<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub4<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub4<D>>::Rm;
}

/// Step 4 of [`SmallDiv`], after subtracting `D` 4 times.
pub trait SmallSub4<D: Static>: Static {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: StaticCmp<D>, D: Static> SmallSub4<D> for T
where
    SCmp<T, D>: SmallRung4<T, D>,
{
    type Q = <SCmp<T, D> as SmallRung4<T, D>>::Q;
    type Rm = <SCmp<T, D> as SmallRung4<T, D>>::Rm;
}

/// Finishes step 4 of [`SmallDiv`], by how the value compares with `D`.
pub trait SmallRung4<T: Static, D: Static>: Ordering {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: Static, D: Static> SmallRung4<T, D> for Less {
    type Q = U4;
    type Rm = T;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung4<T, D> for Equal
where
    <T as StaticSub<D>>::Out: SmallSub5<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub5<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub5<D>>::Rm;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung4<T, D> for Greater
where
    <T as StaticSub<D>>::Out: SmallSub5<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub5<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub5<D>>::Rm;
}

/// Step 5 of [`SmallDiv`], after subtracting `D` 5 times.
pub trait SmallSub5<D: Static>: Static {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: StaticCmp<D>, D: Static> SmallSub5<D> for T
where
    SCmp<T, D>: SmallRung5<T, D>,
{
    type Q = <SCmp<T, D> as SmallRung5<T, D>>::Q;
    type Rm = <SCmp<T, D> as SmallRung5<T, D>>::Rm;
}

/// Finishes step 5 of [`SmallDiv`], by how the value compares with `D`.
pub trait SmallRung5<T: Static, D: Static>: Ordering {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: Static, D: Static> SmallRung5<T, D> for Less {
    type Q = U5;
    type Rm = T;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung5<T, D> for Equal
where
    <T as StaticSub<D>>::Out: SmallSub6<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub6<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub6<D>>::Rm;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung5<T, D> for Greater
where
    <T as StaticSub<D>>::Out: SmallSub6<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub6<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub6<D>>::Rm;
}

/// Step 6 of [`SmallDiv`], after subtracting `D` 6 times.
pub trait SmallSub6<D: Static>: Static {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: StaticCmp<D>, D: Static> SmallSub6<D> for T
where
    SCmp<T, D>: SmallRung6<T, D>,
{
    type Q = <SCmp<T, D> as SmallRung6<T, D>>::Q;
    type Rm = <SCmp<T, D> as SmallRung6<T, D>>::Rm;
}

/// Finishes step 6 of [`SmallDiv`], by how the value compares with `D`.
pub trait SmallRung6<T: Static, D: Static>: Ordering {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: Static, D: Static> SmallRung6<T, D> for Less {
    type Q = U6;
    type Rm = T;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung6<T, D> for Equal
where
    <T as StaticSub<D>>::Out: SmallSub7<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub7<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub7<D>>::Rm;
}

#[cfg(not(doc))]
impl<T: StaticSub<D>, D: Static> SmallRung6<T, D> for Greater
where
    <T as StaticSub<D>>::Out: SmallSub7<D>,
{
    type Q = <<T as StaticSub<D>>::Out as SmallSub7<D>>::Q;
    type Rm = <<T as StaticSub<D>>::Out as SmallSub7<D>>::Rm;
}

/// Step 7 of [`SmallDiv`], after subtracting `D` 7 times.
pub trait SmallSub7<D: Static>: Static {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: StaticCmp<D>, D: Static> SmallSub7<D> for T
where
    SCmp<T, D>: SmallRung7<T, D>,
{
    type Q = <SCmp<T, D> as SmallRung7<T, D>>::Q;
    type Rm = <SCmp<T, D> as SmallRung7<T, D>>::Rm;
}

/// Finishes step 7 of [`SmallDiv`], by how the value compares with `D`.
pub trait SmallRung7<T: Static, D: Static>: Ordering {
    /// The quotient.
    type Q: Static;
    /// The remainder.
    type Rm: Static;
}

#[cfg(not(doc))]
impl<T: Static, D: Static> SmallRung7<T, D> for Less {
    type Q = U7;
    type Rm = T;
}

// No `Equal`/`Greater` rung here: an eighth subtraction would mean a
// quotient digit of eight, which the caller's `remainder < divisor`
// invariant rules out. Having no impl makes that a compile error rather
// than a silent carry.

/// Long division: quotient and remainder, one base-8 digit at a time.
///
/// It also has impls for `D = Z`, with meaningless results. [`StaticDivCeil`]
/// only uses it with a divisor that is not zero.
pub trait StaticDivMod<D: Static>: Static {
    /// `floor(Self / D)`.
    type Quot: Static;
    /// `Self % D`.
    type Rem: Static;
}

#[cfg(not(doc))]
impl<D: Static> StaticDivMod<D> for Z {
    type Quot = Z;
    type Rem = Z;
}

#[cfg(not(doc))]
impl<N: StaticDivMod<D>, D: Static> StaticDivMod<D> for D0<N>
where
    D0<N>: Static,
    Z: PlaceDigit<<N as StaticDivMod<D>>::Rem>,
    <Z as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out: SmallDiv<D>,
    <<Z as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q:
        PlaceDigit<<N as StaticDivMod<D>>::Quot>,
{
    type Quot =
        <<<Z as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q as PlaceDigit<
            <N as StaticDivMod<D>>::Quot,
        >>::Out;
    type Rem = <<Z as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Rm;
}

#[cfg(not(doc))]
impl<N: StaticDivMod<D>, D: Static> StaticDivMod<D> for D1<N>
where
    D1<Z>: PlaceDigit<<N as StaticDivMod<D>>::Rem>,
    <D1<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out: SmallDiv<D>,
    <<D1<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q:
        PlaceDigit<<N as StaticDivMod<D>>::Quot>,
{
    type Quot = <<<D1<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q as PlaceDigit<<N as StaticDivMod<D>>::Quot,>>::Out;
    type Rem = <<D1<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Rm;
}

#[cfg(not(doc))]
impl<N: StaticDivMod<D>, D: Static> StaticDivMod<D> for D2<N>
where
    D2<Z>: PlaceDigit<<N as StaticDivMod<D>>::Rem>,
    <D2<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out: SmallDiv<D>,
    <<D2<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q:
        PlaceDigit<<N as StaticDivMod<D>>::Quot>,
{
    type Quot = <<<D2<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q as PlaceDigit<<N as StaticDivMod<D>>::Quot,>>::Out;
    type Rem = <<D2<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Rm;
}

#[cfg(not(doc))]
impl<N: StaticDivMod<D>, D: Static> StaticDivMod<D> for D3<N>
where
    D3<Z>: PlaceDigit<<N as StaticDivMod<D>>::Rem>,
    <D3<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out: SmallDiv<D>,
    <<D3<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q:
        PlaceDigit<<N as StaticDivMod<D>>::Quot>,
{
    type Quot = <<<D3<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q as PlaceDigit<<N as StaticDivMod<D>>::Quot,>>::Out;
    type Rem = <<D3<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Rm;
}

#[cfg(not(doc))]
impl<N: StaticDivMod<D>, D: Static> StaticDivMod<D> for D4<N>
where
    D4<Z>: PlaceDigit<<N as StaticDivMod<D>>::Rem>,
    <D4<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out: SmallDiv<D>,
    <<D4<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q:
        PlaceDigit<<N as StaticDivMod<D>>::Quot>,
{
    type Quot = <<<D4<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q as PlaceDigit<<N as StaticDivMod<D>>::Quot,>>::Out;
    type Rem = <<D4<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Rm;
}

#[cfg(not(doc))]
impl<N: StaticDivMod<D>, D: Static> StaticDivMod<D> for D5<N>
where
    D5<Z>: PlaceDigit<<N as StaticDivMod<D>>::Rem>,
    <D5<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out: SmallDiv<D>,
    <<D5<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q:
        PlaceDigit<<N as StaticDivMod<D>>::Quot>,
{
    type Quot = <<<D5<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q as PlaceDigit<<N as StaticDivMod<D>>::Quot,>>::Out;
    type Rem = <<D5<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Rm;
}

#[cfg(not(doc))]
impl<N: StaticDivMod<D>, D: Static> StaticDivMod<D> for D6<N>
where
    D6<Z>: PlaceDigit<<N as StaticDivMod<D>>::Rem>,
    <D6<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out: SmallDiv<D>,
    <<D6<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q:
        PlaceDigit<<N as StaticDivMod<D>>::Quot>,
{
    type Quot = <<<D6<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q as PlaceDigit<<N as StaticDivMod<D>>::Quot,>>::Out;
    type Rem = <<D6<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Rm;
}

#[cfg(not(doc))]
impl<N: StaticDivMod<D>, D: Static> StaticDivMod<D> for D7<N>
where
    D7<Z>: PlaceDigit<<N as StaticDivMod<D>>::Rem>,
    <D7<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out: SmallDiv<D>,
    <<D7<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q:
        PlaceDigit<<N as StaticDivMod<D>>::Quot>,
{
    type Quot = <<<D7<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Q as PlaceDigit<<N as StaticDivMod<D>>::Quot,>>::Out;
    type Rem = <<D7<Z> as PlaceDigit<<N as StaticDivMod<D>>::Rem>>::Out as SmallDiv<D>>::Rm;
}

/// Rounds the quotient `Q` up: adds one unless the remainder compared `Equal`
/// to zero.
pub trait CeilBump<Q: Static>: Ordering {
    /// `Q`, or `Q + 1` when the division was inexact.
    type Out: Static;
}

#[cfg(not(doc))]
impl<Q: Static> CeilBump<Q> for Equal {
    type Out = Q;
}

#[cfg(not(doc))]
impl<Q: StaticInc> CeilBump<Q> for Greater {
    type Out = Q::Out;
}

/// Divides a static number by another, rounding up.
///
/// - It takes static numbers only. For labeled numbers, divide their
///   [`value`](Nat::value)s as `usize`.
/// - Dividing by zero does not compile.
pub trait NatDivCeil<Rhs: Nat>: Nat {
    /// `Self / Rhs`, rounded up.
    type Out: Nat;

    /// Returns `self / rhs`, rounded up.
    #[allow(unsafe_code)]
    fn div_ceil(self, rhs: Rhs) -> Self::Out {
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the quotient.
        unsafe {
            <Self::Out as crate::nat::Nat>::from_number_unchecked(
                self.value().div_ceil(rhs.value()),
            )
        }
    }
}

/// [`NatDivCeil`] for static numbers only: the rounded-down quotient, plus one
/// if there is a remainder.
pub trait StaticDivCeil<Rhs: Static>: Static {
    /// `ceil(Self / Rhs)`.
    type Out: Static;
}

#[cfg(not(doc))]
impl<N, D> StaticDivCeil<D> for N
where
    N: StaticDivMod<D>,
    D: Static,
    // `D0<D>` is a number only when `D` is not zero: no dividing by zero.
    D0<D>: Static,
    <N as StaticDivMod<D>>::Rem: StaticCmp<Z>,
    SCmp<<N as StaticDivMod<D>>::Rem, Z>: CeilBump<<N as StaticDivMod<D>>::Quot>,
{
    type Out =
        <SCmp<<N as StaticDivMod<D>>::Rem, Z> as CeilBump<<N as StaticDivMod<D>>::Quot>>::Out;
}

/// `A / B`, rounded up, for static numbers. Dividing by zero does not compile.
pub type DivCeil<A, B> = <A as NatDivCeil<B>>::Out;

// ---------------------------------------------------------------------------
// Powers of two and their logarithm.
// ---------------------------------------------------------------------------

/// Two to the power of a static number.
///
/// It takes static numbers only. For a labeled number, compute the power from
/// its [`value`](Nat::value) as a `usize`.
pub trait NatPow2: Nat {
    /// `2^Self`.
    type Out: Nat;

    /// Returns `2^self`.
    ///
    /// # Panics
    ///
    /// Panics if the value overflows `usize`.
    #[allow(unsafe_code)]
    fn pow2(self) -> Self::Out {
        let value = u32::try_from(self.value())
            .ok()
            .and_then(|exponent| 1usize.checked_shl(exponent))
            .expect("the power of two overflows usize");
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the power,
        // and `value` is exact: it did not overflow.
        unsafe { <Self::Out as crate::nat::Nat>::from_number_unchecked(value) }
    }
}

/// [`NatPow2`] for static numbers only.
///
/// It works digit by digit: `2^(8q + k)` is `(2^q)^8 * 2^k`, so the recursion
/// is as deep as the number has digits, not as large as its value.
pub trait StaticPow2: Static {
    /// `2^Self`.
    type Out: Static;
}

/// `Self * Self`.
pub trait StaticSquare: Static {
    /// The square.
    type Out: Static;
}

impl<X: StaticMul<X>> StaticSquare for X {
    type Out = <X as StaticMul<X>>::Out;
}

/// `Self^8`, as three squares.
type Pow8<X> = <<<X as StaticSquare>::Out as StaticSquare>::Out as StaticSquare>::Out;

/// `128`, the largest power of two a single digit adds.
type U128 = D0<D0<D2<Z>>>;

#[cfg(not(doc))]
impl StaticPow2 for Z {
    type Out = U1;
}

macro_rules! pow2_digits {
    ($($digit:ident => $factor:ty),* $(,)?) => {$(
        #[cfg(not(doc))]
        impl<N> StaticPow2 for $digit<N>
        where
            N: StaticPow2,
            <N as StaticPow2>::Out: StaticSquare,
            <<N as StaticPow2>::Out as StaticSquare>::Out: StaticSquare,
            <<<N as StaticPow2>::Out as StaticSquare>::Out as StaticSquare>::Out: StaticSquare,
            Pow8<<N as StaticPow2>::Out>: StaticMul<$factor>,
            $digit<N>: Static,
        {
            type Out = <Pow8<<N as StaticPow2>::Out> as StaticMul<$factor>>::Out;
        }
    )*};
}
pow2_digits! {
    D0 => U1, D1 => U2, D2 => U4, D3 => U8, D4 => U16, D5 => U32, D6 => U64, D7 => U128,
}

/// `2^A`, for a static number `A`.
pub type Pow2<A> = <A as NatPow2>::Out;

/// The base-2 logarithm of a static power of two.
///
/// It is exact. It is defined only when `Self` is a power of two. So
/// `Log2<Pow2<N>>` is `N`, and `Log2<U6>` does not compile. For a labeled
/// number, use its [`value`](Nat::value) as a `usize`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a static power of two",
    label = "`Log2` is defined only for powers of two",
    note = "`Log2` is exact, so `Log2<Pow2<N>>` is `N`; for a run-time number, use the `value()` as a `usize`"
)]
pub trait NatLog2: Nat {
    /// `log2(Self)`.
    type Out: Nat;

    /// Returns `log2(self)`.
    #[allow(unsafe_code)]
    fn log2(self) -> Self::Out {
        // A power of two has one bit set, so its logarithm is the number of
        // zeros below that bit.
        let value = self.value().trailing_zeros() as usize;
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the
        // logarithm, which is exact for a power of two.
        unsafe { <Self::Out as crate::nat::Nat>::from_number_unchecked(value) }
    }
}

/// [`NatLog2`] for static numbers only.
///
/// In base 8, a power of two is a leading `1`, `2` or `4` followed only by
/// zeros: `2^(3m + r)` is `2^r` and then `m` zero digits. So the logarithm is
/// `r` plus three per zero digit, and any other numeral has no impl.
// Some compilers report this inner bound rather than `NatLog2`, so it carries
// the same message.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a static power of two",
    label = "`Log2` is defined only for powers of two",
    note = "`Log2` is exact, so `Log2<Pow2<N>>` is `N`"
)]
pub trait StaticLog2: Static {
    /// `log2(Self)`.
    type Out: Static;
}

#[cfg(not(doc))]
impl StaticLog2 for D1<Z> {
    type Out = U0;
}

#[cfg(not(doc))]
impl StaticLog2 for D2<Z> {
    type Out = U1;
}

#[cfg(not(doc))]
impl StaticLog2 for D4<Z> {
    type Out = U2;
}

// `D0<Z>` is not a number and `Z` has no impl, so `N` here is not zero.
#[cfg(not(doc))]
impl<N> StaticLog2 for D0<N>
where
    N: StaticLog2,
    D0<N>: Static,
    <N as StaticLog2>::Out: StaticAdd<U3>,
{
    type Out = <<N as StaticLog2>::Out as StaticAdd<U3>>::Out;
}

/// `log2(A)`, for a static power of two `A`.
pub type Log2<A> = <A as NatLog2>::Out;

/// The remainder of a static number divided by 8.
///
/// It takes static numbers only. For a labeled number, take its
/// [`value`](Nat::value) `% 8` as a `usize`.
pub trait NatMod8: Nat {
    /// `Self % 8`.
    type Out: Nat;

    /// Returns `self % 8`.
    #[allow(unsafe_code)]
    fn mod8(self) -> Self::Out {
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the
        // remainder.
        unsafe { <Self::Out as crate::nat::Nat>::from_number_unchecked(self.value() % 8) }
    }
}

/// [`NatMod8`] for static numbers only: the lowest base-8 digit.
pub trait StaticMod8: Static {
    /// `Self % 8`.
    type Out: Static;
}

/// `A % 8`, for a static number `A`.
pub type Mod8<A> = <A as NatMod8>::Out;

/// The remainder of a static number divided by 32.
///
/// It takes static numbers only. For a labeled number, take its
/// [`value`](Nat::value) `% 32` as a `usize`.
pub trait NatMod32: Nat {
    /// `Self % 32`.
    type Out: Nat;

    /// Returns `self % 32`.
    #[allow(unsafe_code)]
    fn mod32(self) -> Self::Out {
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the
        // remainder.
        unsafe { <Self::Out as crate::nat::Nat>::from_number_unchecked(self.value() % 32) }
    }
}

/// [`NatMod32`] for static numbers only: the lowest two base-8 digits, then the
/// remainder by 32 of that.
pub trait StaticMod32: Static {
    /// `Self % 32`.
    type Out: Static;
}

/// `A % 32`, for a static number `A`.
pub type Mod32<A> = <A as NatMod32>::Out;

/// The remainder of a static number divided by 64.
///
/// It takes static numbers only. For a labeled number, take its
/// [`value`](Nat::value) `% 64` as a `usize`.
pub trait NatMod64: Nat {
    /// `Self % 64`.
    type Out: Nat;

    /// Returns `self % 64`.
    #[allow(unsafe_code)]
    fn mod64(self) -> Self::Out {
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the
        // remainder.
        unsafe { <Self::Out as crate::nat::Nat>::from_number_unchecked(self.value() % 64) }
    }
}

/// [`NatMod64`] for static numbers only: the lowest two base-8 digits.
pub trait StaticMod64: Static {
    /// `Self % 64`.
    type Out: Static;
}

/// `A % 64`, for a static number `A`.
pub type Mod64<A> = <A as NatMod64>::Out;

#[cfg(not(doc))]
impl StaticMod8 for Z {
    type Out = Z;
}

#[cfg(not(doc))]
impl StaticMod64 for Z {
    type Out = Z;
}

macro_rules! low_digits {
    ($($digit:ident => $value:ty),* $(,)?) => {$(
        #[cfg(not(doc))]
        impl<N: Static> StaticMod8 for $digit<N>
        where
            $digit<N>: Static,
        {
            type Out = $value;
        }

        // `8 * (N % 8) + digit`: the digit placed over the next one.
        #[cfg(not(doc))]
        impl<N> StaticMod64 for $digit<N>
        where
            N: StaticMod8,
            $value: PlaceDigit<<N as StaticMod8>::Out>,
            $digit<N>: Static,
        {
            type Out = <$value as PlaceDigit<<N as StaticMod8>::Out>>::Out;
        }
    )*};
}
low_digits! {
    D0 => U0, D1 => U1, D2 => U2, D3 => U3, D4 => U4, D5 => U5, D6 => U6, D7 => U7,
}

// 32 divides 64, so `N % 32` is `(N % 64) % 32`, a division of a number below
// 64.
#[cfg(not(doc))]
impl<N> StaticMod32 for N
where
    N: StaticMod64,
    <N as StaticMod64>::Out: StaticDivMod<U32>,
{
    type Out = <<N as StaticMod64>::Out as StaticDivMod<U32>>::Rem;
}

// Min and max over the mixed kinds, where the comparison decides them, are in
// `crate::poly`; see `form::PickMin`. An undecided comparison has no impl.

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nat::Dynamic;
    #[allow(unused_imports)]
    use std::{format, string::String, vec, vec::Vec};

    fn same_type<T>(_: T, _: T) {}

    // The decrement and division tables have no public aliases, so the tests
    // name their results here.
    type Dec<A> = <A as StaticDec>::Out;
    type DivFloor<A, B> = <A as StaticDivMod<B>>::Quot;
    type Rem<A, B> = <A as StaticDivMod<B>>::Rem;

    // -----------------------------------------------------------------
    // StaticDec
    // -----------------------------------------------------------------

    #[test]
    fn dec_grid() {
        same_type(<Dec<U1>>::default(), U0::default());
        same_type(<Dec<U2>>::default(), U1::default());
        same_type(<Dec<U3>>::default(), U2::default());
        same_type(<Dec<U4>>::default(), U3::default());
        same_type(<Dec<U5>>::default(), U4::default());
        same_type(<Dec<U6>>::default(), U5::default());
        same_type(<Dec<U7>>::default(), U6::default());
        same_type(<Dec<U8>>::default(), U7::default());
        same_type(<Dec<U9>>::default(), U8::default());
        same_type(<Dec<U16>>::default(), U15::default());
        same_type(<Dec<U32>>::default(), U31::default());
        same_type(<Dec<U64>>::default(), U63::default());
        assert_eq!(<Dec<U9> as Static>::USIZE, 8);
    }

    // -----------------------------------------------------------------
    // NatSub / Diff
    // -----------------------------------------------------------------

    #[test]
    fn sub_to_zero_is_canonical() {
        // The case called out explicitly: D2<Z> - D2<Z> (2 - 2) must be Z,
        // not D0<Z>. U8 covers the same thing one digit up: D0<D1<Z>> minus
        // itself must not leave a bare D0<Z> behind.
        same_type(<Diff<U2, U2>>::default(), U0::default());
        same_type(<Diff<U8, U8>>::default(), U0::default());
        same_type(<Diff<U1, U1>>::default(), U0::default());
        same_type(<Diff<U64, U64>>::default(), U0::default());
    }

    macro_rules! assert_sub {
        ($a:ident - $b:ident = $c:ident) => {
            same_type(<Diff<$a, $b>>::default(), $c::default());
            assert_eq!(<Diff<$a, $b> as Static>::USIZE, $a::USIZE - $b::USIZE);
        };
    }

    #[test]
    fn sub_grid() {
        // Every pair 0..=8 where a >= b.
        assert_sub!(U0 - U0 = U0);
        assert_sub!(U1 - U0 = U1);
        assert_sub!(U1 - U1 = U0);
        assert_sub!(U2 - U0 = U2);
        assert_sub!(U2 - U1 = U1);
        assert_sub!(U2 - U2 = U0);
        assert_sub!(U3 - U0 = U3);
        assert_sub!(U3 - U1 = U2);
        assert_sub!(U3 - U2 = U1);
        assert_sub!(U3 - U3 = U0);
        assert_sub!(U4 - U0 = U4);
        assert_sub!(U4 - U1 = U3);
        assert_sub!(U4 - U2 = U2);
        assert_sub!(U4 - U3 = U1);
        assert_sub!(U4 - U4 = U0);
        assert_sub!(U5 - U0 = U5);
        assert_sub!(U5 - U1 = U4);
        assert_sub!(U5 - U2 = U3);
        assert_sub!(U5 - U3 = U2);
        assert_sub!(U5 - U4 = U1);
        assert_sub!(U5 - U5 = U0);
        assert_sub!(U6 - U0 = U6);
        assert_sub!(U6 - U1 = U5);
        assert_sub!(U6 - U2 = U4);
        assert_sub!(U6 - U3 = U3);
        assert_sub!(U6 - U4 = U2);
        assert_sub!(U6 - U5 = U1);
        assert_sub!(U6 - U6 = U0);
        assert_sub!(U7 - U0 = U7);
        assert_sub!(U7 - U1 = U6);
        assert_sub!(U7 - U2 = U5);
        assert_sub!(U7 - U3 = U4);
        assert_sub!(U7 - U4 = U3);
        assert_sub!(U7 - U5 = U2);
        assert_sub!(U7 - U6 = U1);
        assert_sub!(U7 - U7 = U0);
        assert_sub!(U8 - U0 = U8);
        assert_sub!(U8 - U1 = U7);
        assert_sub!(U8 - U2 = U6);
        assert_sub!(U8 - U3 = U5);
        assert_sub!(U8 - U4 = U4);
        assert_sub!(U8 - U5 = U3);
        assert_sub!(U8 - U6 = U2);
        assert_sub!(U8 - U7 = U1);
        assert_sub!(U8 - U8 = U0);
    }

    #[test]
    fn nat_sub_static_static() {
        let out: Diff<U7, U3> = U4::default();
        let _ = out;
        same_type(<Diff<U7, U3>>::default(), U4::default());
    }

    /// The context of these tests' labels: one that `#[entype]` could make.
    type Grid = crate::scope::__private::Ctx<'static, crate::scope::__private::RootKey>;
    type A = Dynamic<Grid, U0>;
    type B = Dynamic<Grid, U1>;

    #[test]
    fn nat_sub_runtime() {
        let a = A::trusted(7);
        let b = B::trusted(3);
        let _: A = a + U3 - U3;
        let _: U3 = a + U3 - a;
        assert_eq!((a + b - b).value(), 7);
        assert_eq!((a + U3 - U1).value(), 9);
        assert_eq!((a - a).value(), 0);
    }

    // -----------------------------------------------------------------
    // NatMin / NatMax / Min / Max
    // -----------------------------------------------------------------

    macro_rules! assert_min_max {
        ($a:ident, $b:ident) => {
            let expect_min = $a::USIZE.min($b::USIZE);
            let expect_max = $a::USIZE.max($b::USIZE);
            assert_eq!(<Min<$a, $b> as Nat>::STATIC, Some(expect_min));
            assert_eq!(<Max<$a, $b> as Nat>::STATIC, Some(expect_max));
        };
    }

    #[test]
    fn min_max_grid() {
        assert_min_max!(U0, U0);
        assert_min_max!(U0, U1);
        assert_min_max!(U1, U0);
        assert_min_max!(U1, U1);
        assert_min_max!(U2, U3);
        assert_min_max!(U3, U2);
        assert_min_max!(U3, U3);
        assert_min_max!(U4, U5);
        assert_min_max!(U5, U4);
        assert_min_max!(U6, U6);
        assert_min_max!(U7, U8);
        assert_min_max!(U8, U7);
        assert_min_max!(U0, U8);
        assert_min_max!(U8, U0);
    }

    #[test]
    fn min_max_type_identity() {
        same_type(<Min<U3, U7>>::default(), U3::default());
        same_type(<Max<U3, U7>>::default(), U7::default());
        same_type(<Min<U7, U7>>::default(), U7::default());
        same_type(<Max<U7, U7>>::default(), U7::default());
    }

    #[test]
    fn nat_min_max_runtime() {
        let a = A::trusted(4);
        let b = B::trusted(9);
        // Decided by the types: the result is one of the operands.
        let _: U3 = U3.min(a + U3);
        let _: A = a.min(a + b);
        let _: U0 = a.min(U0::default());
        assert_eq!(U3.max(a + U3).value(), 7);
        assert_eq!(a.max(a + b).value(), 13);
        assert_eq!(a.max(U0::default()).value(), 4);
    }

    // -----------------------------------------------------------------
    // StaticDivMod / NatDivCeil / DivCeil
    // -----------------------------------------------------------------

    macro_rules! assert_div {
        ($n:ident / $d:ident) => {
            let floor_expect = $n::USIZE / $d::USIZE;
            let ceil_expect = $n::USIZE.div_ceil($d::USIZE);
            let rem_expect = $n::USIZE % $d::USIZE;
            assert_eq!(<DivFloor<$n, $d> as Static>::USIZE, floor_expect);
            assert_eq!(<DivCeil<$n, $d> as Nat>::STATIC, Some(ceil_expect));
            assert_eq!(<Rem<$n, $d> as Static>::USIZE, rem_expect);
        };
    }

    #[test]
    #[allow(clippy::modulo_one)]
    fn div_grid() {
        // Dividend 0..=40, divisor 1..=6.
        assert_div!(U0 / U1);
        assert_div!(U0 / U2);
        assert_div!(U0 / U3);
        assert_div!(U1 / U1);
        assert_div!(U1 / U2);
        assert_div!(U1 / U3);
        assert_div!(U2 / U1);
        assert_div!(U2 / U2);
        assert_div!(U2 / U3);
        assert_div!(U3 / U1);
        assert_div!(U3 / U2);
        assert_div!(U3 / U3);
        assert_div!(U3 / U4);
        assert_div!(U4 / U1);
        assert_div!(U4 / U2);
        assert_div!(U4 / U3);
        assert_div!(U4 / U4);
        assert_div!(U4 / U5);
        assert_div!(U5 / U1);
        assert_div!(U5 / U2);
        assert_div!(U5 / U3);
        assert_div!(U5 / U4);
        assert_div!(U5 / U5);
        assert_div!(U6 / U1);
        assert_div!(U6 / U2);
        assert_div!(U6 / U3);
        assert_div!(U6 / U4);
        assert_div!(U6 / U5);
        assert_div!(U6 / U6);
        assert_div!(U7 / U2);
        assert_div!(U7 / U3);
        assert_div!(U7 / U4);
        assert_div!(U8 / U1);
        assert_div!(U8 / U2);
        assert_div!(U8 / U3);
        assert_div!(U8 / U4);
        assert_div!(U8 / U5);
        assert_div!(U8 / U6);
        assert_div!(U9 / U3);
        assert_div!(U9 / U4);
        assert_div!(U16 / U4);
        assert_div!(U16 / U5);
        assert_div!(U17 / U4);
        assert_div!(U20 / U6);
        assert_div!(U25 / U5);
        assert_div!(U25 / U6);
        assert_div!(U32 / U6);
        assert_div!(U63 / U6);
        assert_div!(U64 / U6);
        assert_div!(U64 / U1);
    }

    // -----------------------------------------------------------------
    // NatPow2 / NatLog2 / Pow2 / Log2
    // -----------------------------------------------------------------

    macro_rules! assert_pow2_log2 {
        ($($n:ty),* $(,)?) => {$(
            assert_eq!(<Pow2<$n> as Static>::USIZE, 1usize << <$n as Static>::USIZE);
            // Exact: the logarithm of the power is the exponent, by type.
            same_type(<Log2<Pow2<$n>>>::default(), <$n>::default());
        )*};
    }

    #[test]
    fn pow2_and_log2_are_inverse() {
        assert_pow2_log2!(
            U0, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, U16, U17, U18,
            U19, U20, U21, U22, U23, U24, U31, U32, U33, U40, U48, U56, U62, U63,
        );
    }

    #[cfg(feature = "macros")]
    macro_rules! assert_mods {
        ($($n:ty),* $(,)?) => {$(
            let n = <$n as Static>::USIZE;
            assert_eq!(<Mod8<$n> as Static>::USIZE, n % 8, "{n} % 8");
            assert_eq!(<Mod32<$n> as Static>::USIZE, n % 32, "{n} % 32");
            assert_eq!(<Mod64<$n> as Static>::USIZE, n % 64, "{n} % 64");
        )*};
    }

    #[cfg(feature = "macros")]
    #[test]
    fn mod8_mod32_mod64_grid() {
        type N65 = crate::nat::Static!(65);
        type N95 = crate::nat::Static!(95);
        type N96 = crate::nat::Static!(96);
        type N127 = crate::nat::Static!(127);
        type N128 = crate::nat::Static!(128);
        type N130 = crate::nat::Static!(130);
        type N1000 = crate::nat::Static!(1000);
        type N4097 = crate::nat::Static!(4097);
        assert_mods!(
            U0, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, U16, U17, U18,
            U19, U20, U21, U22, U23, U24, U25, U26, U27, U28, U29, U30, U31, U32, U33, U34, U35,
            U36, U37, U38, U39, U40, U41, U42, U43, U44, U45, U46, U47, U48, U49, U50, U51, U52,
            U53, U54, U55, U56, U57, U58, U59, U60, U61, U62, U63, U64, N65, N95, N96, N127, N128,
            N130, N1000, N4097,
        );
    }

    #[cfg(feature = "macros")]
    #[test]
    fn mods_are_canonical_numerals() {
        same_type(<Mod8<crate::nat::Static!(130)>>::default(), U2::default());
        same_type(<Mod32<crate::nat::Static!(130)>>::default(), U2::default());
        same_type(<Mod64<crate::nat::Static!(130)>>::default(), U2::default());
        same_type(<Mod64<crate::nat::Static!(127)>>::default(), U63::default());
        same_type(<Mod32<crate::nat::Static!(127)>>::default(), U31::default());
        same_type(<Mod8<U64>>::default(), U0::default());
        assert_eq!(
            <crate::nat::Static!(1000)>::default().mod64().value(),
            1000 % 64
        );
        assert_eq!(U13::default().mod8().value(), 5);
    }

    #[test]
    fn pow2_and_log2_compute_the_values() {
        assert_eq!(U5::default().pow2().value(), 32);
        assert_eq!(U10::default().pow2().value(), 1024);
        assert_eq!(<Pow2<U5>>::default().log2().value(), 5);
        same_type(U1::default().log2(), U0::default());
        same_type(U8::default().log2(), U3::default());
        same_type(U64::default().log2(), U6::default());
    }

    #[test]
    fn div_exact_multiple() {
        same_type(<DivFloor<U12, U3>>::default(), U4::default());
        same_type(<DivCeil<U12, U3>>::default(), U4::default());
        same_type(<Rem<U12, U3>>::default(), U0::default());
    }

    #[test]
    fn div_ceil_rounds_up() {
        same_type(<DivFloor<U13, U3>>::default(), U4::default());
        same_type(<DivCeil<U13, U3>>::default(), U5::default());
        same_type(<Rem<U13, U3>>::default(), U1::default());
    }
}
