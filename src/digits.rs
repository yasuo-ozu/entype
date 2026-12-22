// Digits, numerals, and the basic arithmetic on them. Private: `algebra`
// re-exports the numerals, the digits and the `Nat*` traits, and the `Static*`
// traits here are the per-digit tables behind them.
//
// Numbers are written in base 8, lowest digit outermost: `Z` is zero and
// `Dk<N>` is `8N + k`. `D0<Z>` is not a number (`D0` is one only over a tail
// that has a predecessor), so each number has exactly one type.

use crate::algebra::form::{CCons, Form};
use crate::algebra::logic::BreakTie;
use crate::algebra::*;
use crate::nat::{Nat, Static};
use crate::sealed;
use core::marker::PhantomData;

/// The static number 0. It also ends the digits of every static number type.
/// See [Numerals](crate::algebra#numerals).
#[derive(Clone, Copy, Hash, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Z;

/// Prints `U0`.
impl core::fmt::Debug for Z {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("U0")
    }
}

/// Declares the digit types and their impls. `Nat`'s seal, the private
/// `sealed::Backing`, stops other crates from adding digits. The `Static` impls
/// are below: `D0` has its own.
macro_rules! digit_alphabet {
    ($( $(#[$extra:meta])* $digit:ident, )*) => {$(
        #[doc = concat!(
            "A static number: the lowest digit `k` over the higher digits `N`. ",
            "Its value is `8 * N + k`, where `k` is the digit in the type's name. ",
            "See [Numerals](crate::algebra#numerals)."
        )]
        $(#[$extra])*
        #[derive(Clone, Copy, Hash, Default)]
        #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
        pub struct $digit<N>(PhantomData<N>);

        /// Prints the number the way the aliases are named: `U3`. Numbers
        /// above `U64` print the same way, such as `U100`.
        impl<N> core::fmt::Debug for $digit<N>
        where
            $digit<N>: Static,
        {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "U{}", Self::USIZE)
            }
        }

        impl<N> sealed::Sealed for $digit<N> {}

        impl<N> core::fmt::Display for $digit<N>
        where
            $digit<N>: Static,
        {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Display::fmt(&Self::USIZE, f)
            }
        }

        impl<N> core::ops::Deref for $digit<N>
        where
            $digit<N>: Static,
        {
            type Target = usize;

            fn deref(&self) -> &usize {
                &Self::USIZE
            }
        }

        impl<N> PartialEq<usize> for $digit<N>
        where
            $digit<N>: Static,
        {
            fn eq(&self, other: &usize) -> bool {
                Self::USIZE == *other
            }
        }

        impl<N> PartialOrd<usize> for $digit<N>
        where
            $digit<N>: Static,
        {
            fn partial_cmp(&self, other: &usize) -> Option<core::cmp::Ordering> {
                Some(Self::USIZE.cmp(other))
            }
        }

        compare_values!([N,] $digit<N>);
    )*};
}

/// `==` and `<` of a number with any number, by their values, for the number
/// type `$t`: what `PartialEq<R>` and `PartialOrd<R>` for every `R: Nat`
/// give, with `Eq` for `$t` itself. Two numbers of different types compare
/// as `usize`s do; the types learn nothing from the answer (see
/// [`NatCmp`](crate::algebra::NatCmp) for that).
macro_rules! compare_values {
    ([$($g:tt)*] $t:ty) => {
        impl<$($g)* R: Nat> PartialEq<R> for $t
        where
            $t: Nat,
        {
            #[inline]
            fn eq(&self, other: &R) -> bool {
                Nat::value(*self) == Nat::value(*other)
            }
        }

        impl<$($g)* R: Nat> PartialOrd<R> for $t
        where
            $t: Nat,
        {
            #[inline]
            fn partial_cmp(&self, other: &R) -> Option<core::cmp::Ordering> {
                Some(Nat::value(*self).cmp(&Nat::value(*other)))
            }
        }

        impl<$($g)*> Eq for $t where $t: Nat {}
    };
}
pub(crate) use compare_values;

digit_alphabet! {
    /// `D0<Z>` is not a number, because a number has no leading zero. So
    /// `D0` is never directly over [`Z`].
    D0,
    D1,
    D2,
    D3,
    D4,
    D5,
    D6,
    D7,
}

// A nonzero digit is a number over any number, `Z` included.
//
// `Zeros` puts `8N + k` zeros in front of a list, for the digit `k` over `N`:
// one zero, then the zeros of the digit below, `$below`. The digit below `D1`
// is `D0`, which is no number over `Z`, so `D1` puts its zero in front of the
// `8N` zeros of `EightTimes` directly.
macro_rules! static_digits {
    ($($digit:ident = $weight:literal, below $below:ty;)*) => {$(
        // SAFETY: `8 * N + weight` is the value of this digit over `N`.
        #[allow(unsafe_code)]
        unsafe impl<N: Static> Static for $digit<N> {
            const USIZE: usize = 8 * N::USIZE + $weight;
            const REF: &'static Self = &$digit(PhantomData);
            type Zeros<L: Form> = $below;
        }
    )*};
}

/// `L` with `8 * N` zeros in front: `N`'s zeros, eight times over.
type EightTimes<N, L> = <N as Static>::Zeros<
    <N as Static>::Zeros<
        <N as Static>::Zeros<
            <N as Static>::Zeros<
                <N as Static>::Zeros<
                    <N as Static>::Zeros<<N as Static>::Zeros<<N as Static>::Zeros<L>>>,
                >,
            >,
        >,
    >,
>;

static_digits! {
    D1 = 1, below EightTimes<N, CCons<Z, L>>;
    D2 = 2, below <D1<N> as Static>::Zeros<CCons<Z, L>>;
    D3 = 3, below <D2<N> as Static>::Zeros<CCons<Z, L>>;
    D4 = 4, below <D3<N> as Static>::Zeros<CCons<Z, L>>;
    D5 = 5, below <D4<N> as Static>::Zeros<CCons<Z, L>>;
    D6 = 6, below <D5<N> as Static>::Zeros<CCons<Z, L>>;
    D7 = 7, below <D6<N> as Static>::Zeros<CCons<Z, L>>;
}

// `D0` is a number only over a tail that has a predecessor, `StaticDec`, so
// never over `Z`: `D0<Z>` would be a leading zero, a second type for 0. So
// `D0<Z>`, `D1<D0<Z>>` and the like are not numbers, and each number has
// exactly one type, which the comparison tables rely on. Elsewhere,
// `D0<X>: Static` is how a bound says that `X` is not zero.
//
// The condition is a trait on the bare tail rather than one impl per tail
// digit (`D0<Dk<M>>` where `Dk<M>: Static`): with a tail not yet inferred, as
// when an index's type is still open, the stable solver answers
// `N: StaticDec` with "ambiguous" at once, but recurses without end into
// `D0<D0<..>>`.
//
// SAFETY: `8 * N` is the value of `D0` over `N`.
#[allow(unsafe_code)]
unsafe impl<N: StaticDec> Static for D0<N> {
    const USIZE: usize = 8 * N::USIZE;
    const REF: &'static Self = &D0(PhantomData);
    type Zeros<L: Form> = EightTimes<N, L>;
}

impl sealed::Sealed for Z {}

// SAFETY: `Z` is zero.
#[allow(unsafe_code)]
unsafe impl Static for Z {
    const USIZE: usize = 0;
    const REF: &'static Self = &Z;
    type Zeros<L: Form> = L;
}

impl core::fmt::Display for Z {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&0usize, f)
    }
}

impl core::ops::Deref for Z {
    type Target = usize;

    fn deref(&self) -> &usize {
        &0
    }
}

impl PartialEq<usize> for Z {
    fn eq(&self, other: &usize) -> bool {
        *other == 0
    }
}

impl PartialOrd<usize> for Z {
    fn partial_cmp(&self, other: &usize) -> Option<core::cmp::Ordering> {
        Some(0usize.cmp(other))
    }
}

compare_values!([] Z);

/// Places the digit `Self` over `Tail`, giving `8 * Tail + Self`.
///
/// `Self` is a number below 8, not a digit type, because the digit is often
/// computed. A zero digit over [`Z`] gives `Z`: this is what keeps `D0<Z>`
/// from being produced.
pub trait PlaceDigit<Tail: Static> {
    /// The digit placed over `Tail`.
    type Out: Static;
}

// Digit 0 over nothing is nothing: this is the one impl that keeps `D0<Z>`
// from ever being produced.
//
// Unlike the other tables, `PlaceDigit` and `StaticDec` are in doc builds too:
// `D0`'s `Static` impl needs `StaticDec` of its tail, and rustdoc checks that
// numbers such as `U8` are `Static`.
impl PlaceDigit<Z> for Z {
    type Out = Z;
}
/// Writes the [`PlaceDigit`] impls: a zero digit over each nonzero tail, and
/// each nonzero digit over any tail.
macro_rules! place_digits {
    (over_zero [ $($tail:ident)* ], digits [ $($digit:ident)* ]) => {
        $(
            impl<M: Static> PlaceDigit<$tail<M>> for Z
            where
                $tail<M>: Static,
                D0<$tail<M>>: Static,
            {
                type Out = D0<$tail<M>>;
            }
        )*
        $(
            impl<T: Static> PlaceDigit<T> for $digit<Z> {
                type Out = $digit<T>;
            }
        )*
    };
}

place_digits!(
    over_zero [ D0 D1 D2 D3 D4 D5 D6 D7 ],
    digits [ D1 D2 D3 D4 D5 D6 D7 ]);

/// Adds one to a number.
///
/// [`Inc<N>`](Inc) is the same type as [`Sum<N, U1>`](Sum). Use this trait
/// when you mean "one more". It reads better.
// It is also cheaper to check: for a static number it usually takes a single
// step.
pub trait NatInc: Nat {
    /// The type of `Self + 1`. It is a labeled number if `Self` is one.
    type Out: Nat;

    /// Returns `self + 1`.
    ///
    /// # Panics
    ///
    /// Panics if the value overflows `usize`. Only a labeled number can do
    /// that.
    #[allow(unsafe_code)]
    fn inc(self) -> Self::Out {
        let value = self
            .value()
            .checked_add(1)
            .expect("the successor overflows usize");
        // SAFETY: by `Nat`'s contract, this impl's `Out` may hold the
        // successor, and `value` is exact: it did not wrap.
        unsafe { <Self::Out as crate::nat::Nat>::from_number_unchecked(value) }
    }
}

/// [`NatInc`] for static numbers only.
pub trait StaticInc: Static {
    /// `Self + 1`.
    type Out: Static;
}

#[cfg(not(doc))]
impl StaticInc for Z {
    type Out = D1<Z>;
}
/// Writes one impl per digit, mapping `Dk<N>` to a result built from the tail
/// `N`. Each arm gives its own bound on `N`.
macro_rules! per_digit {
    ($table:ident, $tail:ident, { $( $digit:ident : $bound:path => $out:ty, )* }) => {$(
        #[cfg(not(doc))]
        impl<$tail: $bound> $table for $digit<$tail>
        where
            // Only a `D0` puts a condition here: a tail that is not zero.
            $digit<$tail>: Static,
            $out: Static,
        {
            type Out = $out;
        }
    )*};
}

per_digit!(StaticInc, N, {
    D0: Static => D1<N>,
    D1: Static => D2<N>,
    D2: Static => D3<N>,
    D3: Static => D4<N>,
    D4: Static => D5<N>,
    D5: Static => D6<N>,
    D6: Static => D7<N>,
    // The top digit rolls over and carries into the rest.
    D7: StaticInc => D0<N::Out>,
});

/// Adds two numbers. In generic code, this is the bound that gives `+`.
///
/// `N: NatAdd<M>` says three things: `N` is a number, `N + M` exists (through
/// `core::ops::Add`), and the sum is a number too. So generic code can write
/// `n + m` and use the result as a number. The bound holds only where `M` is
/// a number too, but it does not tell generic code so: code that uses `m` as
/// a number states `M: Nat` as well. The type of the sum is
/// [`Sum<N, M>`](Sum), the `Output` of `Add`. It is the simplest type that
/// fits. See [the normal form](crate::algebra#the-normal-form). For `a` and
/// `b`, two labels of one context:
///
/// | Sum | `Sum<A, B>` |
/// |---|---|
/// | two static numbers | the static sum |
/// | `a + U0` | `a`'s type |
/// | `a + U3`, `a + a`, `a + b` | a [`Poly`](struct@crate::poly::Poly) |
///
/// ```
/// use entype::algebra::{NatAdd, Sum, U2, U3, U5};
/// use entype::nat::Nat;
///
/// let _: U5 = U2 + U3;
///
/// fn sum<N: NatAdd<M>, M: Nat>(n: N, m: M) -> Sum<N, M> {
///     n + m
/// }
/// assert_eq!(sum(U2, U3), 5);
/// ```
///
/// This trait holds for every pair of numbers whose sum exists. The
/// crate's `Add` impls for its numbers are what define the sum. This trait
/// only puts what generic code needs from them into one bound. Another crate
/// may write an `Add` impl for a number, with its own type on the right. That
/// is not a sum of two numbers: the right side is not a [`Nat`](trait@Nat),
/// so this trait does not hold for it.
#[diagnostic::on_unimplemented(
    message = "cannot add `{Rhs}` to the number `{Self}`",
    label = "`{Self} + {Rhs}` is not defined",
    note = "in generic code, state each sum you need as a bound on `NatAdd`, such as `N: NatAdd<U3>`",
    note = "labeled numbers combine when the order of their contexts' keys is known here; two contexts with one key combine only when they are one type",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`"
)]
// Sealed by `Nat`, and by `ParamSeal` against a `Rhs` of another crate's.
pub trait NatAdd<Rhs>: Nat + core::ops::Add<Rhs, Output: Nat> + sealed::ParamSeal<Rhs> {
    /// Returns `self + rhs`: the method for `+`.
    ///
    /// # Panics
    ///
    /// Panics if the sum overflows `usize`. Only labeled numbers can do that.
    #[inline]
    fn nat_add(self, rhs: Rhs) -> Sum<Self, Rhs> {
        self + rhs
    }
}

/// [`NatAdd`] for static numbers only. Switches to [`StaticAddCarry`] when a
/// digit sum reaches eight.
///
/// The `Static*` traits are kept apart from the `Nat*` traits on purpose.
/// They have impls only for digit types, so solving them always finishes. With
/// the digit impls on `NatAdd` itself, a goal like `U3: NatAdd<?R>` could loop
/// forever through the [`Poly`](struct@crate::poly::Poly) impls.
//
// Private, but its errors reach users: `NatAdd`'s impl for static numbers
// requires it, so `bool + U3`, or `N + U3` with no bound on `N`, fails here.
#[diagnostic::on_unimplemented(
    message = "cannot add `{Rhs}` to `{Self}`",
    label = "`{Self} + {Rhs}` is not defined",
    note = "in generic code, bound on `NatAdd`, such as `N: NatAdd<U3>`, not on this internal trait"
)]
pub trait StaticAdd<Rhs: Static>: Static {
    /// `Self + Rhs`.
    type Out: Static;
}

/// `Self + Rhs + 1`: addition with a carry, used by [`StaticAdd`].
pub trait StaticAddCarry<Rhs: Static>: Static {
    /// `Self + Rhs + 1`.
    type Out: Static;
}

#[cfg(not(doc))]
impl<M: Static> StaticAdd<M> for Z {
    type Out = M;
}

#[cfg(not(doc))]
impl<M: StaticInc> StaticAddCarry<M> for Z {
    type Out = M::Out;
}

#[cfg(not(doc))]
impl<N: Static> StaticAdd<Z> for D0<N>
where
    D0<N>: Static,
{
    type Out = D0<N>;
}
#[cfg(not(doc))]
impl<N: Static> StaticAddCarry<Z> for D0<N>
where
    D0<N>: StaticInc,
{
    type Out = <D0<N> as StaticInc>::Out;
}
#[cfg(not(doc))]
impl<N: Static> StaticAdd<Z> for D1<N> {
    type Out = D1<N>;
}
#[cfg(not(doc))]
impl<N: Static> StaticAddCarry<Z> for D1<N>
where
    D1<N>: StaticInc,
{
    type Out = <D1<N> as StaticInc>::Out;
}
#[cfg(not(doc))]
impl<N: Static> StaticAdd<Z> for D2<N> {
    type Out = D2<N>;
}
#[cfg(not(doc))]
impl<N: Static> StaticAddCarry<Z> for D2<N>
where
    D2<N>: StaticInc,
{
    type Out = <D2<N> as StaticInc>::Out;
}
#[cfg(not(doc))]
impl<N: Static> StaticAdd<Z> for D3<N> {
    type Out = D3<N>;
}
#[cfg(not(doc))]
impl<N: Static> StaticAddCarry<Z> for D3<N>
where
    D3<N>: StaticInc,
{
    type Out = <D3<N> as StaticInc>::Out;
}
#[cfg(not(doc))]
impl<N: Static> StaticAdd<Z> for D4<N> {
    type Out = D4<N>;
}
#[cfg(not(doc))]
impl<N: Static> StaticAddCarry<Z> for D4<N>
where
    D4<N>: StaticInc,
{
    type Out = <D4<N> as StaticInc>::Out;
}
#[cfg(not(doc))]
impl<N: Static> StaticAdd<Z> for D5<N> {
    type Out = D5<N>;
}
#[cfg(not(doc))]
impl<N: Static> StaticAddCarry<Z> for D5<N>
where
    D5<N>: StaticInc,
{
    type Out = <D5<N> as StaticInc>::Out;
}
#[cfg(not(doc))]
impl<N: Static> StaticAdd<Z> for D6<N> {
    type Out = D6<N>;
}
#[cfg(not(doc))]
impl<N: Static> StaticAddCarry<Z> for D6<N>
where
    D6<N>: StaticInc,
{
    type Out = <D6<N> as StaticInc>::Out;
}
#[cfg(not(doc))]
impl<N: Static> StaticAdd<Z> for D7<N> {
    type Out = D7<N>;
}
#[cfg(not(doc))]
impl<N: Static> StaticAddCarry<Z> for D7<N>
where
    D7<N>: StaticInc,
{
    type Out = <D7<N> as StaticInc>::Out;
}

/// Writes one row of an addition table: a fixed left digit plus each right
/// digit. Each cell is `(right digit, result digit)`. Cells under `carry` have
/// a digit sum of eight or more, so their tails add with a carry.
macro_rules! add_row {
    (
        $table:ident, $lhs:ident,
        plain [ $( ($rhs:ident, $out:ident) )* ],
        carry [ $( ($crhs:ident, $cout:ident) )* ]
    ) => {
        $(
            #[cfg(not(doc))]
            impl<A: StaticAdd<B>, B: Static> $table<$rhs<B>> for $lhs<A>
            where
                $lhs<A>: Static,
                $rhs<B>: Static,
                $out<A::Out>: Static,
            {
                type Out = $out<A::Out>;
            }
        )*
        $(
            #[cfg(not(doc))]
            impl<A: StaticAddCarry<B>, B: Static> $table<$crhs<B>> for $lhs<A>
            where
                $lhs<A>: Static,
                $crhs<B>: Static,
                $cout<A::Out>: Static,
            {
                type Out = $cout<A::Out>;
            }
        )*
    };
}

// `A + B`, digit by digit. Each cell is (right digit, result digit);
// the `carry` half is the columns whose sum reached eight.
#[rustfmt::skip]
add_row!(StaticAdd, D0,
    plain [ (D0, D0) (D1, D1) (D2, D2) (D3, D3) (D4, D4) (D5, D5) (D6, D6) (D7, D7) ],
    carry [  ]);
#[rustfmt::skip]
add_row!(StaticAdd, D1,
    plain [ (D0, D1) (D1, D2) (D2, D3) (D3, D4) (D4, D5) (D5, D6) (D6, D7) ],
    carry [ (D7, D0) ]);
#[rustfmt::skip]
add_row!(StaticAdd, D2,
    plain [ (D0, D2) (D1, D3) (D2, D4) (D3, D5) (D4, D6) (D5, D7) ],
    carry [ (D6, D0) (D7, D1) ]);
#[rustfmt::skip]
add_row!(StaticAdd, D3,
    plain [ (D0, D3) (D1, D4) (D2, D5) (D3, D6) (D4, D7) ],
    carry [ (D5, D0) (D6, D1) (D7, D2) ]);
#[rustfmt::skip]
add_row!(StaticAdd, D4,
    plain [ (D0, D4) (D1, D5) (D2, D6) (D3, D7) ],
    carry [ (D4, D0) (D5, D1) (D6, D2) (D7, D3) ]);
#[rustfmt::skip]
add_row!(StaticAdd, D5,
    plain [ (D0, D5) (D1, D6) (D2, D7) ],
    carry [ (D3, D0) (D4, D1) (D5, D2) (D6, D3) (D7, D4) ]);
#[rustfmt::skip]
add_row!(StaticAdd, D6,
    plain [ (D0, D6) (D1, D7) ],
    carry [ (D2, D0) (D3, D1) (D4, D2) (D5, D3) (D6, D4) (D7, D5) ]);
#[rustfmt::skip]
add_row!(StaticAdd, D7,
    plain [ (D0, D7) ],
    carry [ (D1, D0) (D2, D1) (D3, D2) (D4, D3) (D5, D4) (D6, D5) (D7, D6) ]);

// `A + B + 1`, digit by digit. Each cell is (right digit, result digit);
// the `carry` half is the columns whose sum reached eight.
#[rustfmt::skip]
add_row!(StaticAddCarry, D0,
    plain [ (D0, D1) (D1, D2) (D2, D3) (D3, D4) (D4, D5) (D5, D6) (D6, D7) ],
    carry [ (D7, D0) ]);
#[rustfmt::skip]
add_row!(StaticAddCarry, D1,
    plain [ (D0, D2) (D1, D3) (D2, D4) (D3, D5) (D4, D6) (D5, D7) ],
    carry [ (D6, D0) (D7, D1) ]);
#[rustfmt::skip]
add_row!(StaticAddCarry, D2,
    plain [ (D0, D3) (D1, D4) (D2, D5) (D3, D6) (D4, D7) ],
    carry [ (D5, D0) (D6, D1) (D7, D2) ]);
#[rustfmt::skip]
add_row!(StaticAddCarry, D3,
    plain [ (D0, D4) (D1, D5) (D2, D6) (D3, D7) ],
    carry [ (D4, D0) (D5, D1) (D6, D2) (D7, D3) ]);
#[rustfmt::skip]
add_row!(StaticAddCarry, D4,
    plain [ (D0, D5) (D1, D6) (D2, D7) ],
    carry [ (D3, D0) (D4, D1) (D5, D2) (D6, D3) (D7, D4) ]);
#[rustfmt::skip]
add_row!(StaticAddCarry, D5,
    plain [ (D0, D6) (D1, D7) ],
    carry [ (D2, D0) (D3, D1) (D4, D2) (D5, D3) (D6, D4) (D7, D5) ]);
#[rustfmt::skip]
add_row!(StaticAddCarry, D6,
    plain [ (D0, D7) ],
    carry [ (D1, D0) (D2, D1) (D3, D2) (D4, D3) (D5, D4) (D6, D5) (D7, D6) ]);
#[rustfmt::skip]
add_row!(StaticAddCarry, D7,
    plain [  ],
    carry [ (D0, D0) (D1, D1) (D2, D2) (D3, D3) (D4, D4) (D5, D5) (D6, D6) (D7, D7) ]);

/// Multiplies by eight, by adding a zero as the new lowest digit.
pub trait StaticTimesR: Static {
    /// `Self * 8`.
    type Out: Static;
}

#[cfg(not(doc))]
impl StaticTimesR for Z {
    type Out = Z;
}

per_digit!(StaticTimesR, N, {
    D0: Static => D0<D0<N>>,
    D1: Static => D0<D1<N>>,
    D2: Static => D0<D2<N>>,
    D3: Static => D0<D3<N>>,
    D4: Static => D0<D4<N>>,
    D5: Static => D0<D5<N>>,
    D6: Static => D0<D6<N>>,
    D7: Static => D0<D7<N>>,
});

// `A * (8B + k) = 8 * (A * B) + k * A`. The `k * A` term is what makes a wide
// radix cost more per digit: it is `k - 1` additions, unrolled below.
/// `0 * Self`.
pub trait TimesK0: Static {
    /// The product.
    type Out: Static;
}
#[cfg(not(doc))]
impl<A: Static> TimesK0 for A {
    type Out = Z;
}
/// `1 * Self`.
pub trait TimesK1: Static {
    /// The product.
    type Out: Static;
}
#[cfg(not(doc))]
impl<A: Static> TimesK1 for A {
    type Out = A;
}
/// Declares `TimesK2` to `TimesK7`, each one addition more than the one
/// before. Multiplication uses them to multiply by a single digit.
macro_rules! times_k {
    ($( $mult:literal: $table:ident from $prev:ident, )*) => {$(
        #[doc = concat!("`", stringify!($mult), " * Self`.")]
        pub trait $table: Static {
            /// The product.
            type Out: Static;
        }
        #[cfg(not(doc))]
        impl<A: Static + $prev> $table for A
        where
            A::Out: StaticAdd<A>,
        {
            type Out = <A::Out as StaticAdd<A>>::Out;
        }
    )*};
}

times_k! {
    2: TimesK2 from TimesK1,
    3: TimesK3 from TimesK2,
    4: TimesK4 from TimesK3,
    5: TimesK5 from TimesK4,
    6: TimesK6 from TimesK5,
    7: TimesK7 from TimesK6,
}

/// Multiplies two numbers. In generic code, this is the bound that gives `*`.
///
/// `N: NatMul<M>` says three things: `N` and `M` are numbers, `N * M` exists
/// (through `core::ops::Mul`), and the product is a number too. [`NatAdd`]
/// does the same for `+`. The type of the product is [`Prod<N, M>`](Prod),
/// the `Output` of `Mul`. It is the simplest type that fits. For `a` and `b`,
/// two labels of one context:
///
/// | Product | `Prod<A, B>` |
/// |---|---|
/// | two static numbers | the static product |
/// | anything times `U0` | `U0` |
/// | `a * U1` | `a`'s type |
/// | `a * U2`, `a * a`, `a * b` | a [`Poly`](struct@crate::poly::Poly) |
#[diagnostic::on_unimplemented(
    message = "cannot multiply the number `{Self}` by `{Rhs}`",
    label = "`{Self} * {Rhs}` is not defined",
    note = "in generic code, state each product you need as a bound, such as `N: NatMul<U2>`",
    note = "labeled numbers combine when the order of their contexts' keys is known here; two contexts with one key combine only when they are one type",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N * K)]`"
)]
pub trait NatMul<Rhs: Nat>: Nat + core::ops::Mul<Rhs, Output: Nat> {
    /// Returns `self * rhs`: the method for `*`.
    ///
    /// # Panics
    ///
    /// Panics if the product overflows `usize`. Only labeled numbers can do
    /// that.
    #[inline]
    fn nat_mul(self, rhs: Rhs) -> Prod<Self, Rhs> {
        self * rhs
    }
}

/// [`NatMul`] for static numbers only.
///
/// Recurses on the left operand: `(8A + k) * B = 8 * (A * B) + k * B`. Keep it
/// that way, with a concrete `Self` in every impl. Recursing on the right
/// makes a goal like `U2: StaticMul<_>`, with the right side not yet known,
/// match all eight digit impls and hit the recursion limit (E0275).
//
// Private, but its errors reach users, as with `StaticAdd`.
#[diagnostic::on_unimplemented(
    message = "cannot multiply `{Self}` by `{Rhs}`",
    label = "`{Self} * {Rhs}` is not defined",
    note = "in generic code, bound on `NatMul`, such as `N: NatMul<U2>`, not on this internal trait"
)]
pub trait StaticMul<Rhs: Static>: Static {
    /// `Self * Rhs`.
    type Out: Static;
}

#[cfg(not(doc))]
impl<B: Static> StaticMul<B> for Z {
    type Out = Z;
}
#[cfg(not(doc))]
impl<A: StaticMul<B>, B: Static + TimesK0> StaticMul<B> for D0<A>
where
    D0<A>: Static,
    A::Out: StaticTimesR,
    <A::Out as StaticTimesR>::Out: StaticAdd<B::Out>,
{
    type Out = <<A::Out as StaticTimesR>::Out as StaticAdd<B::Out>>::Out;
}
#[cfg(not(doc))]
impl<A: StaticMul<B>, B: Static + TimesK1> StaticMul<B> for D1<A>
where
    A::Out: StaticTimesR,
    <A::Out as StaticTimesR>::Out: StaticAdd<B::Out>,
{
    type Out = <<A::Out as StaticTimesR>::Out as StaticAdd<B::Out>>::Out;
}
#[cfg(not(doc))]
impl<A: StaticMul<B>, B: Static + TimesK2> StaticMul<B> for D2<A>
where
    A::Out: StaticTimesR,
    <A::Out as StaticTimesR>::Out: StaticAdd<B::Out>,
{
    type Out = <<A::Out as StaticTimesR>::Out as StaticAdd<B::Out>>::Out;
}
#[cfg(not(doc))]
impl<A: StaticMul<B>, B: Static + TimesK3> StaticMul<B> for D3<A>
where
    A::Out: StaticTimesR,
    <A::Out as StaticTimesR>::Out: StaticAdd<B::Out>,
{
    type Out = <<A::Out as StaticTimesR>::Out as StaticAdd<B::Out>>::Out;
}
#[cfg(not(doc))]
impl<A: StaticMul<B>, B: Static + TimesK4> StaticMul<B> for D4<A>
where
    A::Out: StaticTimesR,
    <A::Out as StaticTimesR>::Out: StaticAdd<B::Out>,
{
    type Out = <<A::Out as StaticTimesR>::Out as StaticAdd<B::Out>>::Out;
}
#[cfg(not(doc))]
impl<A: StaticMul<B>, B: Static + TimesK5> StaticMul<B> for D5<A>
where
    A::Out: StaticTimesR,
    <A::Out as StaticTimesR>::Out: StaticAdd<B::Out>,
{
    type Out = <<A::Out as StaticTimesR>::Out as StaticAdd<B::Out>>::Out;
}
#[cfg(not(doc))]
impl<A: StaticMul<B>, B: Static + TimesK6> StaticMul<B> for D6<A>
where
    A::Out: StaticTimesR,
    <A::Out as StaticTimesR>::Out: StaticAdd<B::Out>,
{
    type Out = <<A::Out as StaticTimesR>::Out as StaticAdd<B::Out>>::Out;
}
#[cfg(not(doc))]
impl<A: StaticMul<B>, B: Static + TimesK7> StaticMul<B> for D7<A>
where
    A::Out: StaticTimesR,
    <A::Out as StaticTimesR>::Out: StaticAdd<B::Out>,
{
    type Out = <<A::Out as StaticTimesR>::Out as StaticAdd<B::Out>>::Out;
}

/// The number of bytes that hold this many bits. It takes static numbers
/// only.
pub trait NatBytes: Nat {
    /// `Self / 8`, rounded up.
    type Bytes: Nat;

    /// Returns `self / 8`, rounded up.
    #[allow(unsafe_code)]
    fn byte_count(self) -> Self::Bytes {
        // SAFETY: by `Nat`'s contract, this impl's `Bytes` may hold the byte
        // count.
        unsafe { <Self::Bytes as crate::nat::Nat>::from_number_unchecked(self.value().div_ceil(8)) }
    }
}

/// [`NatBytes`] for static numbers only. Drops the lowest digit, then adds one
/// if that digit was not zero.
pub trait StaticBytes: Static {
    /// `ceil(Self / 8)`.
    type Out: Static;
}

#[cfg(not(doc))]
impl StaticBytes for Z {
    type Out = Z;
}

per_digit!(StaticBytes, N, {
    D0: Static => N,
    D1: StaticInc => <N as StaticInc>::Out,
    D2: StaticInc => <N as StaticInc>::Out,
    D3: StaticInc => <N as StaticInc>::Out,
    D4: StaticInc => <N as StaticInc>::Out,
    D5: StaticInc => <N as StaticInc>::Out,
    D6: StaticInc => <N as StaticInc>::Out,
    D7: StaticInc => <N as StaticInc>::Out,
});

/// Compares a number with another number, or with [`Inf`]. Every number is
/// less than `Inf`.
#[diagnostic::on_unimplemented(
    message = "cannot compare the number `{Self}` with `{Rhs}`",
    label = "`{Self}` and `{Rhs}` cannot be compared",
    note = "in generic code, state each comparison you need as a bound, such as `N: NatCmp<U3>`",
    note = "labeled numbers combine when the order of their contexts' keys is known here; two contexts with one key combine only when they are one type",
    note = "in a generic function the key of a caller's context is not known, and the arguments of `#[entype]` state `+`, `-`, `*`, `max(..)` and `min(..)` of the caller's number `N` and a label of the function's own, as `#[entype(N + K)]` for `entype!(K @ v)`, but no comparison"
)]
// Sealed by `Nat`, and by `ParamSeal` against a `Rhs` of another crate's.
pub trait NatCmp<Rhs>: Nat + sealed::ParamSeal<Rhs> {
    /// How the two compare:
    ///
    /// - [`Less`], [`Equal`] or [`Greater`] when the types decide it.
    /// - [`AtMost`] or [`AtLeast`] when the types decide part of it.
    /// - [`core::cmp::Ordering`] when only the run-time values decide it.
    type Out: Ordering;

    /// Compares the values and returns the result as `Out`. `Rhs` must be a
    /// number, because [`Inf`] has no value.
    #[allow(unsafe_code)]
    fn cmp(self, rhs: Rhs) -> Self::Out
    where
        Rhs: Nat,
    {
        let ordering = self.value().cmp(&rhs.value());
        // SAFETY: `Out` is what the types decide about the two numbers, and
        // each value is what its type says, so the values compare as `Out`
        // allows. `Rhs: Nat` keeps this to the crate's own numbers.
        unsafe { Self::Out::from_ordering(ordering).unwrap_unchecked() }
    }
}

/// [`NatCmp`] for static numbers only. Compares the higher digits first; the
/// lowest digit only breaks a tie.
pub trait StaticCmp<Rhs: Static>: Static {
    /// [`Less`], [`Equal`] or [`Greater`].
    type Out: Ordering;
}

#[cfg(not(doc))]
impl StaticCmp<Z> for Z {
    type Out = Equal;
}

// Any canonical digit over anything is at least one, so it beats zero.
#[cfg(not(doc))]
impl<M: Static> StaticCmp<D0<M>> for Z
where
    D0<M>: Static,
{
    type Out = Less;
}
#[cfg(not(doc))]
impl<N: Static> StaticCmp<Z> for D0<N>
where
    D0<N>: Static,
{
    type Out = Greater;
}
#[cfg(not(doc))]
impl<M: Static> StaticCmp<D1<M>> for Z {
    type Out = Less;
}
#[cfg(not(doc))]
impl<N: Static> StaticCmp<Z> for D1<N> {
    type Out = Greater;
}
#[cfg(not(doc))]
impl<M: Static> StaticCmp<D2<M>> for Z {
    type Out = Less;
}
#[cfg(not(doc))]
impl<N: Static> StaticCmp<Z> for D2<N> {
    type Out = Greater;
}
#[cfg(not(doc))]
impl<M: Static> StaticCmp<D3<M>> for Z {
    type Out = Less;
}
#[cfg(not(doc))]
impl<N: Static> StaticCmp<Z> for D3<N> {
    type Out = Greater;
}
#[cfg(not(doc))]
impl<M: Static> StaticCmp<D4<M>> for Z {
    type Out = Less;
}
#[cfg(not(doc))]
impl<N: Static> StaticCmp<Z> for D4<N> {
    type Out = Greater;
}
#[cfg(not(doc))]
impl<M: Static> StaticCmp<D5<M>> for Z {
    type Out = Less;
}
#[cfg(not(doc))]
impl<N: Static> StaticCmp<Z> for D5<N> {
    type Out = Greater;
}
#[cfg(not(doc))]
impl<M: Static> StaticCmp<D6<M>> for Z {
    type Out = Less;
}
#[cfg(not(doc))]
impl<N: Static> StaticCmp<Z> for D6<N> {
    type Out = Greater;
}
#[cfg(not(doc))]
impl<M: Static> StaticCmp<D7<M>> for Z {
    type Out = Less;
}
#[cfg(not(doc))]
impl<N: Static> StaticCmp<Z> for D7<N> {
    type Out = Greater;
}

/// Writes one row of the comparison table: a fixed left digit against each
/// right digit. `greater` and `less` list the digits it beats and loses to,
/// which matter only when the tails are equal.
macro_rules! cmp_row {
    ($lhs:ident, greater [ $($lo:ident)* ], equal $eq:ident, less [ $($hi:ident)* ]) => {
        $(
            #[cfg(not(doc))]
            impl<N: StaticCmp<M>, M: Static> StaticCmp<$lo<M>> for $lhs<N>
            where
                N::Out: BreakTie<Greater>,
                $lhs<N>: Static,
                $lo<M>: Static,
            {
                type Out = <N::Out as BreakTie<Greater>>::Out;
            }
        )*
        #[cfg(not(doc))]
        impl<N: StaticCmp<M>, M: Static> StaticCmp<$eq<M>> for $lhs<N>
        where
            $lhs<N>: Static,
            $eq<M>: Static,
        {
            type Out = N::Out;
        }
        $(
            #[cfg(not(doc))]
            impl<N: StaticCmp<M>, M: Static> StaticCmp<$hi<M>> for $lhs<N>
            where
                N::Out: BreakTie<Less>,
                $lhs<N>: Static,
                $hi<M>: Static,
            {
                type Out = <N::Out as BreakTie<Less>>::Out;
            }
        )*
    };
}

// Which digit beats which, once the tails have had their say.
#[rustfmt::skip]
cmp_row!(D0,
    greater [  ],
    equal D0,
    less [ D1 D2 D3 D4 D5 D6 D7 ]);
#[rustfmt::skip]
cmp_row!(D1,
    greater [ D0 ],
    equal D1,
    less [ D2 D3 D4 D5 D6 D7 ]);
#[rustfmt::skip]
cmp_row!(D2,
    greater [ D0 D1 ],
    equal D2,
    less [ D3 D4 D5 D6 D7 ]);
#[rustfmt::skip]
cmp_row!(D3,
    greater [ D0 D1 D2 ],
    equal D3,
    less [ D4 D5 D6 D7 ]);
#[rustfmt::skip]
cmp_row!(D4,
    greater [ D0 D1 D2 D3 ],
    equal D4,
    less [ D5 D6 D7 ]);
#[rustfmt::skip]
cmp_row!(D5,
    greater [ D0 D1 D2 D3 D4 ],
    equal D5,
    less [ D6 D7 ]);
#[rustfmt::skip]
cmp_row!(D6,
    greater [ D0 D1 D2 D3 D4 D5 ],
    equal D6,
    less [ D7 ]);
#[rustfmt::skip]
cmp_row!(D7,
    greater [ D0 D1 D2 D3 D4 D5 D6 ],
    equal D7,
    less [  ]);

// Numerals, generated: `Un` is `n` in base 8 with the low digit outermost.
// Each is a type and, under the same name, a constant of that type, as `Z`
// is a type and its value: `U3` in a type, and `n + U3` in an expression.

/// Declares the numerals' constants, one per alias below.
macro_rules! numeral_values {
    ($($name:ident = $value:expr;)*) => {$(
        #[doc = concat!("The static number `", stringify!($name), "` as a value, for use in expressions such as `n + ", stringify!($name), "`.")]
        pub const $name: $name = $value;
    )*};
}

numeral_values! {
    U0 = Z;
    U1 = D1(PhantomData);
    U2 = D2(PhantomData);
    U3 = D3(PhantomData);
    U4 = D4(PhantomData);
    U5 = D5(PhantomData);
    U6 = D6(PhantomData);
    U7 = D7(PhantomData);
    U8 = D0(PhantomData);
    U9 = D1(PhantomData);
    U10 = D2(PhantomData);
    U11 = D3(PhantomData);
    U12 = D4(PhantomData);
    U13 = D5(PhantomData);
    U14 = D6(PhantomData);
    U15 = D7(PhantomData);
    U16 = D0(PhantomData);
    U17 = D1(PhantomData);
    U18 = D2(PhantomData);
    U19 = D3(PhantomData);
    U20 = D4(PhantomData);
    U21 = D5(PhantomData);
    U22 = D6(PhantomData);
    U23 = D7(PhantomData);
    U24 = D0(PhantomData);
    U25 = D1(PhantomData);
    U26 = D2(PhantomData);
    U27 = D3(PhantomData);
    U28 = D4(PhantomData);
    U29 = D5(PhantomData);
    U30 = D6(PhantomData);
    U31 = D7(PhantomData);
    U32 = D0(PhantomData);
    U33 = D1(PhantomData);
    U34 = D2(PhantomData);
    U35 = D3(PhantomData);
    U36 = D4(PhantomData);
    U37 = D5(PhantomData);
    U38 = D6(PhantomData);
    U39 = D7(PhantomData);
    U40 = D0(PhantomData);
    U41 = D1(PhantomData);
    U42 = D2(PhantomData);
    U43 = D3(PhantomData);
    U44 = D4(PhantomData);
    U45 = D5(PhantomData);
    U46 = D6(PhantomData);
    U47 = D7(PhantomData);
    U48 = D0(PhantomData);
    U49 = D1(PhantomData);
    U50 = D2(PhantomData);
    U51 = D3(PhantomData);
    U52 = D4(PhantomData);
    U53 = D5(PhantomData);
    U54 = D6(PhantomData);
    U55 = D7(PhantomData);
    U56 = D0(PhantomData);
    U57 = D1(PhantomData);
    U58 = D2(PhantomData);
    U59 = D3(PhantomData);
    U60 = D4(PhantomData);
    U61 = D5(PhantomData);
    U62 = D6(PhantomData);
    U63 = D7(PhantomData);
    U64 = D0(PhantomData);
}

/// The static number 0.
pub type U0 = Z;
/// The static number 1.
pub type U1 = D1<Z>;
/// The static number 2.
pub type U2 = D2<Z>;
/// The static number 3.
pub type U3 = D3<Z>;
/// The static number 4.
pub type U4 = D4<Z>;
/// The static number 5.
pub type U5 = D5<Z>;
/// The static number 6.
pub type U6 = D6<Z>;
/// The static number 7.
pub type U7 = D7<Z>;
/// The static number 8.
pub type U8 = D0<D1<Z>>;
/// The static number 9.
pub type U9 = D1<D1<Z>>;
/// The static number 10.
pub type U10 = D2<D1<Z>>;
/// The static number 11.
pub type U11 = D3<D1<Z>>;
/// The static number 12.
pub type U12 = D4<D1<Z>>;
/// The static number 13.
pub type U13 = D5<D1<Z>>;
/// The static number 14.
pub type U14 = D6<D1<Z>>;
/// The static number 15.
pub type U15 = D7<D1<Z>>;
/// The static number 16.
pub type U16 = D0<D2<Z>>;
/// The static number 17.
pub type U17 = D1<D2<Z>>;
/// The static number 18.
pub type U18 = D2<D2<Z>>;
/// The static number 19.
pub type U19 = D3<D2<Z>>;
/// The static number 20.
pub type U20 = D4<D2<Z>>;
/// The static number 21.
pub type U21 = D5<D2<Z>>;
/// The static number 22.
pub type U22 = D6<D2<Z>>;
/// The static number 23.
pub type U23 = D7<D2<Z>>;
/// The static number 24.
pub type U24 = D0<D3<Z>>;
/// The static number 25.
pub type U25 = D1<D3<Z>>;
/// The static number 26.
pub type U26 = D2<D3<Z>>;
/// The static number 27.
pub type U27 = D3<D3<Z>>;
/// The static number 28.
pub type U28 = D4<D3<Z>>;
/// The static number 29.
pub type U29 = D5<D3<Z>>;
/// The static number 30.
pub type U30 = D6<D3<Z>>;
/// The static number 31.
pub type U31 = D7<D3<Z>>;
/// The static number 32.
pub type U32 = D0<D4<Z>>;
/// The static number 33.
pub type U33 = D1<D4<Z>>;
/// The static number 34.
pub type U34 = D2<D4<Z>>;
/// The static number 35.
pub type U35 = D3<D4<Z>>;
/// The static number 36.
pub type U36 = D4<D4<Z>>;
/// The static number 37.
pub type U37 = D5<D4<Z>>;
/// The static number 38.
pub type U38 = D6<D4<Z>>;
/// The static number 39.
pub type U39 = D7<D4<Z>>;
/// The static number 40.
pub type U40 = D0<D5<Z>>;
/// The static number 41.
pub type U41 = D1<D5<Z>>;
/// The static number 42.
pub type U42 = D2<D5<Z>>;
/// The static number 43.
pub type U43 = D3<D5<Z>>;
/// The static number 44.
pub type U44 = D4<D5<Z>>;
/// The static number 45.
pub type U45 = D5<D5<Z>>;
/// The static number 46.
pub type U46 = D6<D5<Z>>;
/// The static number 47.
pub type U47 = D7<D5<Z>>;
/// The static number 48.
pub type U48 = D0<D6<Z>>;
/// The static number 49.
pub type U49 = D1<D6<Z>>;
/// The static number 50.
pub type U50 = D2<D6<Z>>;
/// The static number 51.
pub type U51 = D3<D6<Z>>;
/// The static number 52.
pub type U52 = D4<D6<Z>>;
/// The static number 53.
pub type U53 = D5<D6<Z>>;
/// The static number 54.
pub type U54 = D6<D6<Z>>;
/// The static number 55.
pub type U55 = D7<D6<Z>>;
/// The static number 56.
pub type U56 = D0<D7<Z>>;
/// The static number 57.
pub type U57 = D1<D7<Z>>;
/// The static number 58.
pub type U58 = D2<D7<Z>>;
/// The static number 59.
pub type U59 = D3<D7<Z>>;
/// The static number 60.
pub type U60 = D4<D7<Z>>;
/// The static number 61.
pub type U61 = D5<D7<Z>>;
/// The static number 62.
pub type U62 = D6<D7<Z>>;
/// The static number 63.
pub type U63 = D7<D7<Z>>;
/// The static number 64.
pub type U64 = D0<D0<D1<Z>>>;
