//! Proofs that a number lies in a range.
//!
//! An [`InRange<LB, N, UB>`] is a proof that `LB <= N < UB`. Here `LB`, `N`
//! and `UB` are number types. All numbers of one type have the same value. So
//! a check made once at run time holds wherever those types appear.
//!
//! The methods of a number make the check and give you the proof:
//!
//! - [`a.below(b)`](crate::nat::Nat::below) gives `InRange<U0, A, B>`.
//! - [`a.at_most(b)`](crate::nat::Nat::at_most) gives `InRange<U0, A, B + 1>`.
//! - [`a.at_least(l)`](crate::nat::Nat::at_least) and
//!   [`a.above(l)`](crate::nat::Nat::above) set the lower bound instead.
//!
//! A proof has the same four methods. Each sets one bound and keeps the other,
//! so `i.at_least(U1)?.below(n)?` gives `1 <= i < n`.
//!
//! A proof holds its three numbers. A static number takes no space, and a
//! labeled number takes one `usize`. Any of the three may also be a plain
//! `usize`, such as an index from outside. Then the proof is about that value,
//! and it holds the value. [`Side`] lists what can stand there. For example,
//! [`position`](crate::iter::FixedIterator::position) gives an
//! `InRange<U0, usize, N>`, and that indexes an array of length `N`.
//!
//! A proof about labels has their context in its type. So the proof cannot
//! leave the block that made those labels.
//!
//! An `InRange` also holds the two distances to its bounds:
//!
//! - `dl = n - lb`, the distance from the lower bound.
//! - `du = ub - n`, the distance to the upper bound.
//!
//! After a check at run time, the distances are `usize`s. With the upper bound
//! [`Inf`], as [`at_least`](crate::nat::Nat::at_least) gives, `du` is `Inf`
//! too. When the types already show the range, [`InRange::by_types`] makes the
//! proof with no check. Then the distances are numbers, of the types `DL` and
//! `DU`.
//!
//! [`InRange::transit`] chains two proofs. The upper bound of the first proof
//! is the number of the second. It must be a number, not a `usize`:
//!
//! ```
//! # #[cfg(feature = "macros")] {
//! use entype::prelude::*;
//!
//! #[entype]
//! fn chain(x: usize, y: usize, z: usize) -> bool {
//!     let a = entype!(x);
//!     let b = entype!(y);
//!     let c = entype!(z);
//!     let Some(ab) = a.below(b) else { return false }; // a < b
//!     let Some(bc) = b.below(c) else { return false }; // b < c
//!     let _ac = ab.transit(bc); // a < c
//!     true
//! }
//! assert!(chain(1, 2, 3));
//! # }
//! ```
//!
//! [`Within<LB, UB>`] accepts either kind of evidence that a number lies in
//! `LB <= n < UB`:
//!
//! - A proof, also one for a narrower range.
//! - A number whose type already lies there, such as `U3` for `U0..U5`, or
//!   `a` for `U0..a + 1`.

use crate::algebra::{
    Compare, D0, D1, D2, D3, D4, D5, D6, D7, Diff, Inc, Inf, IsAtMost, IsLess, NatCmp, NatInc,
    NatSub, U0, Z,
};
use crate::nat::Nat;
use crate::poly::Poly;
use core::fmt;
use core::ops::Deref;

// ---------------------------------------------------------------------------
// What can stand on a side
// ---------------------------------------------------------------------------

/// A value that can be a bound or the number of a proof: a number or a plain
/// `usize`.
///
/// The type of a number fixes its value. A `usize` has no such type, so a
/// proof about it holds the value as it is.
///
/// This trait is sealed, so only this crate implements it.
// Sealed by `ProofSeal`, which every number has: `Nat` does not bring
// `Sealed`, so `Sealed` would make `N: Nat` too weak for `N: Side`.
pub trait Side: Copy + crate::sealed::ProofSeal {
    /// Returns the value as a `usize`.
    fn to_usize(self) -> usize;
}

impl<N: Nat> Side for N {
    fn to_usize(self) -> usize {
        self.value()
    }
}

impl crate::sealed::Sealed for usize {}

impl Side for usize {
    fn to_usize(self) -> usize {
        self
    }
}

// ---------------------------------------------------------------------------
// InRange
// ---------------------------------------------------------------------------

/// A proof that `LB <= N < UB`.
///
/// It holds five values:
///
/// - The bounds `lb` and `ub`.
/// - The number `n`.
/// - The distances `dl = n - lb` and `du = ub - n`.
///
/// `DL` and `DU` are `usize`, unless the types show the distances, as with
/// [`by_types`](Self::by_types). An `InRange` derefs to `n`. The
/// [module docs](self) say more.
///
/// ```
/// use entype::algebra::{U0, U2, U5};
/// use entype::proof::InRange;
///
/// let p = InRange::<U0, _, U5>::new(U2::default()).unwrap();
/// assert_eq!((*p, p.dl(), p.du()), (U2::default(), 2, 3));
/// assert!(InRange::<U0, _, U2>::new(U5::default()).is_none());
/// ```
pub struct InRange<LB, N, UB, DL = usize, DU = usize> {
    lb: LB,
    n: N,
    ub: UB,
    dl: DL,
    du: DU,
}

impl<LB, N, UB, DL, DU> InRange<LB, N, UB, DL, DU> {
    /// The proof about these five numbers, which the caller has checked.
    pub(crate) fn trusted(lb: LB, n: N, ub: UB, dl: DL, du: DU) -> Self {
        InRange { lb, n, ub, dl, du }
    }
}

impl<LB: Nat, N: Side, UB: Nat> InRange<LB, N, UB> {
    /// Checks at run time that `lb <= n < ub`. Returns the proof, or `None` if
    /// it does not hold.
    ///
    /// The bounds `lb` and `ub` are numbers. `n` is a number or a plain
    /// `usize`, such as an index from outside. A proof about a `usize` is about
    /// that value, which the proof holds. See [`Side`].
    ///
    /// ```
    /// use entype::algebra::{U2, U5};
    /// use entype::proof::InRange;
    ///
    /// let p = InRange::new_in_range(U2::default(), 3usize, U5::default()).unwrap();
    /// assert_eq!((*p, p.dl(), p.du()), (3, 1, 2));
    /// assert!(InRange::new_in_range(U2::default(), 5usize, U5::default()).is_none());
    /// assert!(InRange::new_in_range(U2::default(), 1usize, U5::default()).is_none());
    /// ```
    pub fn new_in_range(lb: LB, n: N, ub: UB) -> Option<Self> {
        let (lb_v, n_v, ub_v) = (lb.value(), n.to_usize(), ub.value());
        (lb_v <= n_v && n_v < ub_v).then(|| Self::trusted(lb, n, ub, n_v - lb_v, ub_v - n_v))
    }

    /// Makes the proof that `lb <= n < ub`, with no check.
    ///
    /// # Safety
    ///
    /// `lb <= n < ub` must hold. Code that takes the proof relies on it. For
    /// example, an array indexed by a false `InRange` reads out of bounds.
    #[allow(unsafe_code)]
    pub unsafe fn new_in_range_unchecked(lb: LB, n: N, ub: UB) -> Self {
        let (lb_v, n_v, ub_v) = (lb.value(), n.to_usize(), ub.value());
        debug_assert!(lb_v <= n_v && n_v < ub_v);
        Self::trusted(lb, n, ub, n_v.wrapping_sub(lb_v), ub_v.wrapping_sub(n_v))
    }
}

impl<LB: Nat + Default, N: Nat, UB: Nat + Default> InRange<LB, N, UB> {
    /// Checks at run time that `LB <= n < UB`. Returns the proof, or `None` if
    /// it does not hold. [`new_in_range`](Self::new_in_range) takes the
    /// bounds as values.
    pub fn new(n: N) -> Option<Self> {
        Self::new_in_range(LB::default(), n, UB::default())
    }

    /// Makes the proof that `LB <= n < UB`, with no check.
    ///
    /// # Safety
    ///
    /// `LB <= n < UB` must hold. Code that takes the proof relies on it. For
    /// example, an array indexed by a false `InRange` reads out of bounds.
    #[allow(unsafe_code)]
    pub unsafe fn new_unchecked(n: N) -> Self {
        // SAFETY: the caller's promise, with the bounds of the types.
        unsafe { Self::new_in_range_unchecked(LB::default(), n, UB::default()) }
    }
}

impl<LB, N, UB> InRange<LB, N, UB, Diff<N, LB>, Diff<UB, N>>
where
    LB: Nat,
    N: NatSub<LB> + NatCmp<UB>,
    UB: NatSub<N>,
    Compare<N, UB>: IsLess,
{
    /// Makes the proof that `lb <= n < ub` when the types show it.
    ///
    /// There is no check at run time. If the types do not show the range, the
    /// call does not compile. The distances are numbers, `n - lb` and
    /// `ub - n`.
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::algebra::{U1, Z};
    /// use entype::array::Array;
    /// use entype::entype;
    /// use entype::iter::{FixedIterator, range};
    /// use entype::proof::InRange;
    ///
    /// #[entype]
    /// fn rest(x: usize, y: usize) -> Vec<usize> {
    ///     let m = entype!(x);
    ///     let n = entype!(y);
    ///     // The types show `0 <= m < m + n + 1`. `du` is the number `n + 1`.
    ///     let len = m + n + U1;
    ///     let p = InRange::by_types(Z, m, len);
    ///     let a: Array<_, usize> = range(Z, len).collect();
    ///     a.fixed_iter().skip(p).copied().collect()
    /// }
    /// assert_eq!(rest(2, 3), [2, 3, 4, 5]);
    /// # }
    /// ```
    pub fn by_types(lb: LB, n: N, ub: UB) -> Self {
        Self::trusted(lb, n, ub, n - lb, ub - n)
    }
}

impl<LB: Copy, N: Copy, UB: Copy, DL: Copy, DU: Copy> InRange<LB, N, UB, DL, DU> {
    /// Returns the lower bound.
    pub fn lb(self) -> LB {
        self.lb
    }

    /// Returns the upper bound. `n` is below it.
    pub fn ub(self) -> UB {
        self.ub
    }

    /// Returns the distance from the lower bound, `n - lb`.
    pub fn dl(self) -> DL {
        self.dl
    }

    /// Returns the distance to the upper bound, `ub - n`. It is at least 1.
    pub fn du(self) -> DU {
        self.du
    }

    /// Chains two proofs. From this proof of `lb <= n < ub` and a proof of
    /// `ub < c`, it makes the proof of `lb <= n < c`.
    ///
    /// The new distance to the upper bound, `c - n`, is worked out at run time
    /// as a `usize`.
    ///
    /// The shared `ub` must be a number, not a `usize`. The type of a number
    /// fixes its value, so both proofs are about the same value. Two `usize`s
    /// could hold two different values.
    pub fn transit<LB2, C, DL2, DU2>(
        self,
        next: InRange<LB2, UB, C, DL2, DU2>,
    ) -> InRange<LB, N, C, DL, usize>
    where
        N: Side,
        UB: Nat,
        C: Side,
    {
        let du = next.ub.to_usize() - self.n.to_usize();
        InRange::trusted(self.lb, self.n, next.ub, self.dl, du)
    }
}

impl<LB, N, UB, DL, DU> Deref for InRange<LB, N, UB, DL, DU> {
    type Target = N;

    fn deref(&self) -> &N {
        &self.n
    }
}

impl<LB: Copy, N: Copy, UB: Copy, DL: Copy, DU: Copy> Clone for InRange<LB, N, UB, DL, DU> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<LB: Copy, N: Copy, UB: Copy, DL: Copy, DU: Copy> Copy for InRange<LB, N, UB, DL, DU> {}

impl<LB, N, UB, DL, DU> fmt::Debug for InRange<LB, N, UB, DL, DU>
where
    LB: fmt::Debug,
    N: fmt::Debug,
    UB: fmt::Debug,
    DL: fmt::Debug,
    DU: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InRange")
            .field("lb", &self.lb)
            .field("n", &self.n)
            .field("ub", &self.ub)
            .field("dl", &self.dl)
            .field("du", &self.du)
            .finish()
    }
}

impl<LB, N, UB, DL, DU> crate::sealed::Sealed for InRange<LB, N, UB, DL, DU> {}

// ---------------------------------------------------------------------------
// Evidence
// ---------------------------------------------------------------------------

/// Evidence that a number, [`n`](Evidence::n), lies in the range
/// `LB <= n < UB`.
///
/// Evidence is one of these:
///
/// - An [`InRange`] whose bounds lie within `LB` and `UB` by the types. For
///   example, a proof that `n < m` also shows `n < m + 1`.
/// - A number whose type lies in the range by [`NatCmp`]. For example, `U3`
///   lies in `U0..U5`, and `a` lies in `U0..a + 1`.
///
/// `UB` may be [`Inf`]. Every number is below `Inf`, so `Within<LB, Inf>` is
/// evidence that a number is at least `LB`.
///
/// Where it is used:
///
/// - An array of length `D` takes a `Within<U0, D>` as an index, with no
///   bounds check.
/// - [`take`](crate::iter::FixedIterator::take),
///   [`skip`](crate::iter::FixedIterator::skip),
///   [`range`](crate::iter::range) and [`split_at`][array-split-at] take a
///   `Within` from `U0` up to one past the count or length. That is evidence
///   of a number at most the count or length.
///
/// This trait is sealed, so only this crate implements it. The uses above rely
/// on that.
///
#[doc = "[array-split-at]: crate::array::View::split_at"]
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not show that a number lies in `{LB}..{UB}`",
    note = "use a proof `InRange` within those bounds, or a number whose type lies in them",
    note = "to check a `usize` at run time, make the proof on purpose, as `i.below(n)`"
)]
// Sealed by `Evidence` and by `WithinSeal`, which needs both bounds to be
// numbers or `Inf`: the orphan rules alone allow a bound of another crate's.
pub trait Within<LB, UB>: Evidence + crate::sealed::WithinSeal<LB, UB> {}

/// Evidence about one number, such as a [`Within`]. [`n`](Self::n) returns
/// that number.
///
/// For an [`InRange`], it is the number of the proof. For a number, it is the
/// number itself. `P::N` names the number of any evidence `P`, without a
/// `Within` bound.
// A trait of its own, apart from the bounds, so that `P::N` names the number
// with no goal on the bounds: its impls have no conditions.
pub trait Evidence: Copy + crate::sealed::Sealed {
    /// The type of the number: a number type, or `usize` for a plain index.
    type N: Side;

    /// Returns the number.
    fn n(self) -> Self::N;
}

impl<LB: Copy, N: Side, UB: Copy, DL: Copy, DU: Copy> Evidence for InRange<LB, N, UB, DL, DU> {
    type N = N;

    fn n(self) -> N {
        self.n
    }
}

// A proof within the requested bounds: `lb <= lb'` and `ub' <= ub`.
// Errors name `Within` itself, not the comparison inside.
#[diagnostic::do_not_recommend]
impl<LB, N, UB, DL, DU, LB2, UB2> Within<LB2, UB2> for InRange<LB, N, UB, DL, DU>
where
    LB: Nat,
    N: Side,
    UB: Nat + NatCmp<UB2>,
    DL: Copy,
    DU: Copy,
    LB2: Nat + NatCmp<LB>,
    Compare<LB2, LB>: IsAtMost,
    Compare<UB, UB2>: IsAtMost,
{
}

// The seal of `Within`, which the bounds of each `Within` impl prove: the
// lower bound is a number, and `NatCmp`'s seal gives the upper one.
impl<LB, N, UB, DL, DU, LB2, UB2> crate::sealed::WithinSeal<LB2, UB2> for InRange<LB, N, UB, DL, DU>
where
    LB2: crate::sealed::ProofSeal,
    UB: crate::sealed::ParamSeal<UB2>,
{
}

// A proof with no upper bound, as `at_least` gives: it shows `Within<_, Inf>`
// only.
#[diagnostic::do_not_recommend]
impl<LB, N, DL, DU, LB2> Within<LB2, Inf> for InRange<LB, N, Inf, DL, DU>
where
    LB: Nat,
    N: Side,
    DL: Copy,
    DU: Copy,
    LB2: Nat + NatCmp<LB>,
    Compare<LB2, LB>: IsAtMost,
{
}

// A number whose type lies in the range: one impl per kind of number, so that
// an `InRange` matches only its own impls. With a key per function, a goal
// that more than one impl matches is costly: the compiler tries each impl
// against the context before it picks one.
// Errors name `Within` itself, not the comparison inside.
macro_rules! within_by_type {
    ($([$($g:tt)*] $t:ty),* $(,)?) => {$(
        #[diagnostic::do_not_recommend]
        impl<$($g)* LB, UB> Within<LB, UB> for $t
        where
            $t: Nat + NatCmp<UB>,
            LB: Nat + NatCmp<$t>,
            Compare<LB, $t>: IsAtMost,
            Compare<$t, UB>: IsLess,
        {}
        impl<$($g)* LB, UB> crate::sealed::WithinSeal<LB, UB> for $t
        where
            LB: crate::sealed::ProofSeal,
            $t: crate::sealed::ParamSeal<UB>,
        {}
        impl<$($g)*> Evidence for $t
        where
            $t: Nat,
        {
            type N = $t;

            fn n(self) -> $t {
                self
            }
        }
    )*};
}

// `Evidence` needs `Sealed`, which `Nat` does not bring. Each of these types
// has a `Sealed` impl.
within_by_type! {
    [] Z,
    [M: crate::nat::Static,] D0<M>,
    [M: crate::nat::Static,] D1<M>,
    [M: crate::nat::Static,] D2<M>,
    [M: crate::nat::Static,] D3<M>,
    [M: crate::nat::Static,] D4<M>,
    [M: crate::nat::Static,] D5<M>,
    [M: crate::nat::Static,] D6<M>,
    [M: crate::nat::Static,] D7<M>,
    [Cx, F: crate::algebra::form::Form,] Poly<Cx, F>,
}

// ---------------------------------------------------------------------------
// Checks on a proof
// ---------------------------------------------------------------------------

impl<N: Side> InRange<U0, N, Inf, usize, Inf> {
    /// `0 <= n < Inf`: where the checks of a number or a `usize` start.
    pub(crate) fn of(n: N) -> Self {
        InRange::trusted(U0::default(), n, Inf, n.to_usize(), Inf)
    }
}

/// The checks of a number, [`Nat::below`] and the rest, for a plain `usize`,
/// such as an index from outside. The proof is about that value, which it
/// holds.
///
/// This trait is sealed, and only `usize` implements it. It is in the
/// [prelude](crate::prelude).
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "macros"))] {
/// use entype::algebra::Z;
/// use entype::array::Array;
/// use entype::iter::range;
/// use entype::prelude::*;
///
/// #[entype]
/// fn read(index: usize, len: usize) -> Option<usize> {
///     let n = entype!(len);
///     let a: Array<_, usize> = range(Z, n).map(|x| x * 10).collect();
///     let i = index.below(n)?; // checked once
///     Some(a[i]) // no bounds check
/// }
/// assert_eq!(read(2, 4), Some(20));
/// assert_eq!(read(4, 4), None);
/// # }
/// ```
pub trait UsizeBounds: crate::sealed::Sealed {
    /// Checks `self < ub`. See [`Nat::below`].
    fn below<B: Side>(self, ub: B) -> Option<InRange<U0, usize, B>>;
    /// Checks `self <= b`. See [`Nat::at_most`].
    fn at_most<B: NatInc>(self, b: B) -> Option<InRange<U0, usize, Inc<B>>>;
    /// Checks `self >= lb`. See [`Nat::at_least`].
    fn at_least<L: Side>(self, lb: L) -> Option<InRange<L, usize, Inf, usize, Inf>>;
    /// Checks `self > lb`. See [`Nat::above`].
    fn above<L: NatInc>(self, lb: L) -> Option<InRange<Inc<L>, usize, Inf, usize, Inf>>;
}

impl UsizeBounds for usize {
    fn below<B: Side>(self, ub: B) -> Option<InRange<U0, usize, B>> {
        InRange::of(self).below(ub)
    }
    fn at_most<B: NatInc>(self, b: B) -> Option<InRange<U0, usize, Inc<B>>> {
        InRange::of(self).at_most(b)
    }
    fn at_least<L: Side>(self, lb: L) -> Option<InRange<L, usize, Inf, usize, Inf>> {
        InRange::of(self).at_least(lb)
    }
    fn above<L: NatInc>(self, lb: L) -> Option<InRange<Inc<L>, usize, Inf, usize, Inf>> {
        InRange::of(self).above(lb)
    }
}

// A proof narrows from either side: each check sets one bound and keeps the
// other. A number's own checks, which start from `0..Inf`, are on `Nat`.
impl<LB: Copy, N: Side, UB: Copy, DL: Copy, DU: Copy> InRange<LB, N, UB, DL, DU> {
    /// Checks `n < ub` at run time. Returns the proof with the upper bound
    /// `ub` and the same lower bound, or `None` if `n >= ub`.
    ///
    /// `ub` is a number or a `usize`. For a number, see
    /// [`Nat::below`].
    pub fn below<B: Side>(self, ub: B) -> Option<InRange<LB, N, B, DL>> {
        let (n, b) = (self.n.to_usize(), ub.to_usize());
        // Checked: `n < b`.
        (n < b).then(|| InRange::trusted(self.lb, self.n, ub, self.dl, b - n))
    }

    /// Checks `n <= b` at run time. Returns the proof with the upper bound
    /// `b + 1` and the same lower bound, or `None` if `n > b`.
    ///
    /// `b` must be a number, not a `usize`.
    pub fn at_most<B: NatInc>(self, b: B) -> Option<InRange<LB, N, Inc<B>, DL>> {
        let (n, bv) = (self.n.to_usize(), b.value());
        // Checked: `n <= bv`, so `n < bv + 1`.
        (n <= bv).then(|| InRange::trusted(self.lb, self.n, b.inc(), self.dl, bv + 1 - n))
    }

    /// Checks `n >= lb` at run time. Returns the proof with the lower bound
    /// `lb` and the same upper bound, or `None` if `n < lb`.
    ///
    /// `lb` is a number or a `usize`. For a number, see
    /// [`Nat::at_least`].
    pub fn at_least<L: Side>(self, lb: L) -> Option<InRange<L, N, UB, usize, DU>> {
        let (n, l) = (self.n.to_usize(), lb.to_usize());
        // Checked: `l <= n`.
        (n >= l).then(|| InRange::trusted(lb, self.n, self.ub, n - l, self.du))
    }

    /// Checks `n > lb` at run time. Returns the proof with the lower bound
    /// `lb + 1` and the same upper bound, or `None` if `n <= lb`.
    ///
    /// `lb` must be a number, not a `usize`.
    pub fn above<L: NatInc>(self, lb: L) -> Option<InRange<Inc<L>, N, UB, usize, DU>> {
        let (n, l) = (self.n.to_usize(), lb.value());
        // Checked: `l < n`, so `l + 1 <= n`.
        (n > l).then(|| InRange::trusted(lb.inc(), self.n, self.ub, n - l - 1, self.du))
    }
}
