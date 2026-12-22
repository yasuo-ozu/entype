//! [`View`], the elements of an array in place, what indexes it, and the
//! iterators over its elements. None of this needs an allocator: a `&View` is
//! a pointer, and for a labeled length the length too.

use crate::algebra::{Inc, NatInc, NatSub, U0, U1};
use crate::iter::{Counted, DoubleEndedFixedIterator, FixedIterator, IntoFixedIterator};
use crate::nat::Nat;
use crate::proof::{Evidence, Side, Within};
use core::fmt::{self, Debug};
use core::marker::PhantomData;
use core::panic::{RefUnwindSafe, UnwindSafe};

use crate::sealed::{Elements, TOKEN};

// ---------------------------------------------------------------------------
// The view
// ---------------------------------------------------------------------------

/// `D` elements of `T` in a row, in place: what an [`Array`] derefs to, and
/// what [`get`](Self::get) gives for a part. It is borrowed as `&View<D, T>`,
/// as a slice is borrowed as `&[T]`.
///
/// It has the memory representation of std's. For a static `D` it is sized,
/// as `[T; D]` is, and a `&View` is as a `&[T; D]`: one pointer. For a labeled
/// `D` it is unsized, as `[T]` is, and a `&View` is as a `&[T]`: a pointer and
/// the length, the value of `D`. Your `unsafe` code may rely on this.
///
/// It derefs to a slice, takes evidence with `[]`, and [`get`](Self::get)
/// takes evidence or a part.
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// use entype::algebra::{U0, U1, U2, U3, U5, Z};
/// use entype::array::{Array, View, span};
/// use entype::iter::{FixedIterator, range};
///
/// let a: Array<U5, usize> = range(Z, U5).collect();
/// assert_eq!(a[U1], 1); // the types show `1 < 5`: no bounds check
/// let tail: &View<U3, usize> = &a[U2..]; // a part of length `5 - 2`
/// assert_eq!((tail[U0], tail.dim()), (2, U3));
/// assert_eq!(a[span(U1, U3)], [1, 2]);
/// # }
/// ```
#[doc = "[`Array`]: crate::array::Array"]
#[repr(transparent)]
pub struct View<D: Nat, T> {
    elements: Elements<D, T>,
}

// SAFETY: a `View` holds `D` elements of `T` and nothing else, as `[T]` does.
// `D` is only a type here, and `dim` makes one from the length: a number holds
// a `usize` at most, and none is tied to a thread.
#[allow(unsafe_code)]
unsafe impl<D: Nat, T: Send> Send for View<D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Nat, T: Sync> Sync for View<D, T> {}
// The other auto traits likewise follow `T`. For a generic `D`, the compiler
// cannot see through the elements' type to find them.
impl<D: Nat, T: Unpin> Unpin for View<D, T> {}
impl<D: Nat, T: UnwindSafe> UnwindSafe for View<D, T> {}
impl<D: Nat, T: RefUnwindSafe> RefUnwindSafe for View<D, T> {}

impl<D: Nat, T> View<D, T> {
    /// The view of `elements`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) fn from_elements(elements: &Elements<D, T>) -> &Self {
        // SAFETY: `View` is `repr(transparent)` over its elements.
        unsafe { &*(elements as *const Elements<D, T> as *const Self) }
    }

    /// The view of `elements`, mutably.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) fn from_elements_mut(elements: &mut Elements<D, T>) -> &mut Self {
        // SAFETY: as for `from_elements`.
        unsafe { &mut *(elements as *mut Elements<D, T> as *mut Self) }
    }

    /// # Safety
    ///
    /// For `'r`, `first` points to `dim` elements of `T` in a row, which
    /// nothing mutates except inside an `UnsafeCell`, as for
    /// [`core::slice::from_raw_parts`].
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn from_raw_parts<'r>(first: *const T, dim: D) -> &'r Self {
        // SAFETY: the caller's promise, and `View` is `repr(transparent)`
        // over the elements that `elements_ptr` points to.
        unsafe { &*(D::elements_ptr(TOKEN, first, dim) as *const Self) }
    }

    /// # Safety
    ///
    /// For `'r`, `first` points to `dim` elements of `T` in a row, which
    /// nothing else reads or writes, as for
    /// [`core::slice::from_raw_parts_mut`].
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn from_raw_parts_mut<'r>(first: *mut T, dim: D) -> &'r mut Self {
        // SAFETY: as for `from_raw_parts`.
        unsafe { &mut *(D::elements_ptr_mut(TOKEN, first, dim) as *mut Self) }
    }

    /// Returns the length, as a number of type `D`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn dim(&self) -> D {
        // SAFETY: every view is made for a number of type `D` (see
        // `from_raw_parts` and `Array`'s `Deref`).
        unsafe { D::elements_dim(TOKEN, &self.elements) }
    }

    /// Returns an element or a part, with no check at run time: what `index`
    /// gives. See [`ArrayIndex`].
    #[inline(always)]
    pub fn get<I: ArrayIndex<D, T>>(&self, index: I) -> &I::Output {
        index.get(self)
    }

    /// Returns an element or a part, mutably, with no check at run time:
    /// what `index` gives. See [`ArrayIndex`].
    #[inline(always)]
    pub fn get_mut<I: ArrayIndex<D, T>>(&mut self, index: I) -> &mut I::Output {
        index.get_mut(self)
    }

    /// Borrows the first element.
    ///
    /// It compiles only where the types prove `D >= 1`. So it returns `&T`,
    /// not an `Option`, and there is no check at run time. It hides the slice
    /// method `first`. You can still call that as `a.as_slice().first()`.
    #[allow(unsafe_code)]
    pub fn first(&self) -> &T
    where
        D: NatSub<U1>,
    {
        // SAFETY: the types prove `D >= 1`, so element 0 is there.
        unsafe { self.as_slice().get_unchecked(0) }
    }

    /// Mutably borrows the first element. See [`first`](Self::first).
    #[allow(unsafe_code)]
    pub fn first_mut(&mut self) -> &mut T
    where
        D: NatSub<U1>,
    {
        // SAFETY: as for `first`.
        unsafe { self.as_mut_slice().get_unchecked_mut(0) }
    }

    /// Borrows the last element. See [`first`](Self::first).
    #[allow(unsafe_code)]
    pub fn last(&self) -> &T
    where
        D: NatSub<U1>,
    {
        let cells = self.as_slice();
        // SAFETY: the types prove `D >= 1`, so element `D - 1` is there.
        unsafe { cells.get_unchecked(cells.len().wrapping_sub(1)) }
    }

    /// Mutably borrows the last element. See [`first`](Self::first).
    #[allow(unsafe_code)]
    pub fn last_mut(&mut self) -> &mut T
    where
        D: NatSub<U1>,
    {
        let cells = self.as_mut_slice();
        let last = cells.len().wrapping_sub(1);
        // SAFETY: as for `last`.
        unsafe { cells.get_unchecked_mut(last) }
    }

    /// Splits this into the first `i` elements and the rest. `i` must be
    /// evidence that it is at most `D`, as for `Array::into_split_at`.
    #[allow(clippy::type_complexity)]
    pub fn split_at<P, N, R>(&self, i: P) -> (&View<N, T>, &View<R, T>)
    where
        D: NatInc + NatSub<N, Output = R>,
        P: Within<U0, Inc<D>> + Evidence<N = N>,
        N: Nat,
        R: Nat,
    {
        (self.get(..i), self.get(i..))
    }

    /// Swaps the elements at `a` and `b`, with no check at run time: each must
    /// be evidence that it is less than `D`, as for `[]`. It hides the slice
    /// method `swap`, which takes `usize`s and checks them. You can still call
    /// that as `a.as_mut_slice().swap(i, j)`.
    // Zero cost: two loads and two stores. `tests/zero_cost.rs` checks it.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn swap<P, Q>(&mut self, a: P, b: Q)
    where
        P: Within<U0, D>,
        Q: Within<U0, D>,
    {
        let elements = self.as_mut_slice();
        let len = elements.len();
        let (i, j) = (proven_index::<D, P>(a, len), proven_index::<D, Q>(b, len));
        let first = elements.as_mut_ptr();
        // SAFETY: the evidence shows `i` and `j` are below `D`, the length.
        // `ptr::swap` allows the two to be one element.
        unsafe { core::ptr::swap(first.add(i), first.add(j)) }
    }

    /// Splits this into the first `i` elements and the rest, mutably. See
    /// [`split_at`](Self::split_at).
    #[allow(clippy::type_complexity, unsafe_code)]
    pub fn split_at_mut<P, N, R>(&mut self, i: P) -> (&mut View<N, T>, &mut View<R, T>)
    where
        D: NatInc + NatSub<N, Output = R>,
        P: Within<U0, Inc<D>> + Evidence<N = N>,
        N: Nat,
        R: Nat,
    {
        let dim = self.dim().value();
        let i = i.n();
        let at = i.value();
        let first = (self as *mut Self).cast::<T>();
        // SAFETY: the evidence shows `i <= D`, so the two parts are within
        // this view and do not overlap, and `R` is `D - i`. Both come from
        // one pointer, which borrows all of `self`.
        unsafe {
            (
                View::from_raw_parts_mut(first, i),
                View::from_raw_parts_mut(first.wrapping_add(at), len_between(at, dim)),
            )
        }
    }

    /// Iterates over the elements by reference, as a [`FixedIterator`] of
    /// count `D`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn fixed_iter(&self) -> FixedIter<'_, D, T> {
        // SAFETY: the slice has the `D` elements.
        unsafe { FixedIter::new(self.as_slice(), self.dim()) }
    }

    /// Iterates over the elements by mutable reference, as a
    /// [`FixedIterator`] of count `D`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn fixed_iter_mut(&mut self) -> FixedIterMut<'_, D, T> {
        let dim = self.dim();
        // SAFETY: the slice has the `D` elements.
        unsafe { FixedIterMut::new(self.as_mut_slice(), dim) }
    }

    /// The elements, as a slice. Plain `usize` indices go through it, with
    /// the slice's check.
    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        D::elements_as_slice(TOKEN, &self.elements)
    }

    /// The elements, as a mutable slice.
    #[inline(always)]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        D::elements_as_mut_slice(TOKEN, &mut self.elements)
    }

    /// The elements as std borrows them, with no check at run time. For a
    /// static `D`, `Ok` with the Rust array, laid out as this view is; `N`
    /// must be the length, and a check when the code is built makes sure. For
    /// a labeled `D`, `Err` with the slice.
    ///
    /// It costs nothing: it gives the same pointer, as another type.
    // `tests/zero_cost.rs` checks it is one block, with no branch or call.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn as_std<const N: usize>(&self) -> Result<&[T; N], &[T]> {
        const {
            assert!(
                same_length::<D, N>(),
                "the view's length is not the Rust array's"
            )
        }
        if D::STATIC.is_none() {
            return Err(self.as_slice());
        }
        // SAFETY: a static length is `N`, checked above, so the elements are
        // laid out as `[T; N]`.
        Ok(unsafe { &*self.as_slice().as_ptr().cast::<[T; N]>() })
    }

    /// The elements as std borrows them mutably. See [`as_std`](Self::as_std).
    /// It costs nothing either.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn as_std_mut<const N: usize>(&mut self) -> Result<&mut [T; N], &mut [T]> {
        const {
            assert!(
                same_length::<D, N>(),
                "the view's length is not the Rust array's"
            )
        }
        if D::STATIC.is_none() {
            return Err(self.as_mut_slice());
        }
        // SAFETY: as for `as_std`, through a unique borrow.
        Ok(unsafe { &mut *self.as_mut_slice().as_mut_ptr().cast::<[T; N]>() })
    }
}

/// Whether `D` is `N`, when its type fixes it. A labeled length passes: its
/// value is not known when the code is built.
pub(crate) const fn same_length<D: Nat, const N: usize>() -> bool {
    match D::STATIC {
        Some(len) => len == N,
        None => true,
    }
}

/// Gives the elements as a slice.
impl<D: Nat, T> core::ops::Deref for View<D, T> {
    type Target = [T];

    #[inline(always)]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

/// Gives the elements as a mutable slice.
impl<D: Nat, T> core::ops::DerefMut for View<D, T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<D: Nat, T: Debug> Debug for View<D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}

impl<D: Nat, T: PartialEq<U>, U> PartialEq<View<D, U>> for View<D, T> {
    fn eq(&self, other: &View<D, U>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<D: Nat, T: Eq> Eq for View<D, T> {}

impl<D: Nat, T: PartialEq<U>, U> PartialEq<[U]> for View<D, T> {
    fn eq(&self, other: &[U]) -> bool {
        self.as_slice() == other
    }
}

impl<D: Nat, T: PartialEq<U>, U, const N: usize> PartialEq<[U; N]> for View<D, T> {
    fn eq(&self, other: &[U; N]) -> bool {
        self.as_slice() == &other[..]
    }
}

// ---------------------------------------------------------------------------
// `[]` and `get`: an element by evidence, or a part
// ---------------------------------------------------------------------------

/// What [`View::get`] and `[]` take, for a view of length `D`. None is
/// checked at run time:
///
/// - Evidence that the index is less than `D`, a [`Within<U0, D>`]. It gives
///   that element.
/// - `..`, `P..`, `..P` and `..=P`, with `P` evidence of a number, and
///   [`span`]`(a, b)`. Each gives a [`View`] of that part, whose length is
///   worked out by type: `..P` is `P` long, and `P..` is `D - P` long.
#[diagnostic::on_unimplemented(
    message = "a view of length `{D}` cannot `get` by `{Self}`",
    label = "not an index or a part of this view",
    note = "`get` takes evidence that an index is less than `D`, or `..`, `P..`, `..P`, `..=P` or `span(a, b)` with numbers or proofs whose types put them within `D`"
)]
pub trait ArrayIndex<D: Nat, T> {
    /// What `get` gives a reference to: `T`, or a [`View`] of the part.
    type Output: ?Sized;

    #[doc(hidden)]
    fn get(self, view: &View<D, T>) -> &Self::Output;

    #[doc(hidden)]
    fn get_mut(self, view: &mut View<D, T>) -> &mut Self::Output;
}

/// An element, by evidence that its index is less than `D`, a
/// [`Within<U0, D>`]. There is no bounds check.
// Errors name the indexing, not the evidence inside.
#[diagnostic::do_not_recommend]
// Zero cost: one load, as for `[]`.
impl<D: Nat, T, P: Within<U0, D>> ArrayIndex<D, T> for P {
    type Output = T;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get(self, view: &View<D, T>) -> &T {
        let cells = view.as_slice();
        let i = proven_index::<D, P>(self, cells.len());
        // SAFETY: `i` is less than the length, as `proven_index` says why.
        unsafe { cells.get_unchecked(i) }
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get_mut(self, view: &mut View<D, T>) -> &mut T {
        let cells = view.as_mut_slice();
        let i = proven_index::<D, P>(self, cells.len());
        // SAFETY: as for `get`.
        unsafe { cells.get_unchecked_mut(i) }
    }
}

/// Indexes the elements by evidence that the index is less than `D`, a
/// [`Within<U0, D>`]: a proof `InRange`, or a number whose type is less than
/// `D`. There is no check at run time.
// Zero cost: one load. `tests/zero_cost.rs` checks it.
impl<D: Nat, T, P: Within<U0, D>> core::ops::Index<P> for View<D, T> {
    type Output = T;

    #[inline(always)]
    fn index(&self, index: P) -> &T {
        ArrayIndex::get(index, self)
    }
}

// Zero cost: one store. `tests/zero_cost.rs` checks it.
impl<D: Nat, T, P: Within<U0, D>> core::ops::IndexMut<P> for View<D, T> {
    #[inline(always)]
    fn index_mut(&mut self, index: P) -> &mut T {
        ArrayIndex::get_mut(index, self)
    }
}

/// The index that `index` is evidence for. It is less than `len`, the length
/// of a view of length `D`: `Within` is sealed, so `index` is a proof, which
/// holds by a check at run time or by the types, that its number or index is
/// below a bound that `NatCmp` puts at or below `D`, or a number whose type
/// `NatCmp` puts below `D`. Those comparisons are true: `Nat` is sealed, and
/// each static number has one type (`D0` needs a tail that is not zero). Every
/// number of type `D` holds the length.
#[inline(always)]
fn proven_index<D: Nat, P: Within<U0, D>>(index: P, len: usize) -> usize {
    let i = index.n().to_usize();
    debug_assert!(i < len);
    i
}

/// The length `end - start`, with no check: `start <= end`.
///
/// # Safety
///
/// `start <= end`, and `L` is the type of `end - start`.
#[allow(unsafe_code)]
#[inline(always)]
unsafe fn len_between<L: Nat>(start: usize, end: usize) -> L {
    // SAFETY: the caller's types make `end - start` the number of type `L`.
    unsafe { L::from_number_unchecked(end.wrapping_sub(start)) }
}

/// The elements from `start` up to `end`, for [`View::get`] and `[]`:
/// `span(U1, U3)` is elements 1 and 2. `end - start` must be a number by type,
/// so `start <= end`. The part is `end - start` long.
pub fn span<A: Nat, B: NatSub<A>>(start: A, end: B) -> Span<A, B> {
    Span { start, end }
}

/// A part from one number up to another: what [`span`] makes.
#[derive(Clone, Copy, Debug)]
pub struct Span<A, B> {
    start: A,
    end: B,
}

// The `ArrayIndex`, `Index` and `IndexMut` impls of a part. `$part` works out
// `(start, len)` from the range `$this` and the view's length `$dim`, and must
// keep the part within the view: each use says why it does.
macro_rules! index_part {
    ($(
        $(#[$attr:meta])*
        impl[$($params:tt)*] $range:ty => $len:ty where [$($bounds:tt)*]
        |$this:ident, $dim:tt| $part:block
    )*) => {$(
        $(#[$attr])*
        // Zero cost: a part is only pointer arithmetic. `tests/zero_cost.rs`
        // checks that `split_at` or `span`, then an index, is a load.
        impl<D, T, $($params)*> ArrayIndex<D, T> for $range
        where
            $($bounds)*
        {
            type Output = View<$len, T>;

            #[inline(always)]
            #[allow(unsafe_code)]
            fn get(self, view: &View<D, T>) -> &View<$len, T> {
                let ($this, $dim) = (self, view.dim().value());
                let (start, len): (usize, $len) = $part;
                let first = (view as *const View<D, T>).cast::<T>();
                // SAFETY: `$part` keeps the part within the view, which this
                // borrows.
                unsafe { View::from_raw_parts(first.wrapping_add(start), len) }
            }

            #[inline(always)]
            #[allow(unsafe_code)]
            fn get_mut(self, view: &mut View<D, T>) -> &mut View<$len, T> {
                let ($this, $dim) = (self, view.dim().value());
                let (start, len): (usize, $len) = $part;
                let first = (view as *mut View<D, T>).cast::<T>();
                // SAFETY: as for `get`, mutably.
                unsafe { View::from_raw_parts_mut(first.wrapping_add(start), len) }
            }
        }

        $(#[$attr])*
        impl<D, T, $($params)*> core::ops::Index<$range> for View<D, T>
        where
            $($bounds)*
        {
            type Output = View<$len, T>;

            #[inline(always)]
            fn index(&self, index: $range) -> &View<$len, T> {
                ArrayIndex::get(index, self)
            }
        }

        impl<D, T, $($params)*> core::ops::IndexMut<$range> for View<D, T>
        where
            $($bounds)*
        {
            #[inline(always)]
            fn index_mut(&mut self, index: $range) -> &mut View<$len, T> {
                ArrayIndex::get_mut(index, self)
            }
        }
    )*};
}

/// `..`: the whole view.
impl<D: Nat, T> ArrayIndex<D, T> for core::ops::RangeFull {
    type Output = View<D, T>;

    #[inline(always)]
    fn get(self, view: &View<D, T>) -> &View<D, T> {
        view
    }

    #[inline(always)]
    fn get_mut(self, view: &mut View<D, T>) -> &mut View<D, T> {
        view
    }
}

/// `..`: the whole view.
impl<D: Nat, T> core::ops::Index<core::ops::RangeFull> for View<D, T> {
    type Output = View<D, T>;

    #[inline(always)]
    fn index(&self, _: core::ops::RangeFull) -> &View<D, T> {
        self
    }
}

impl<D: Nat, T> core::ops::IndexMut<core::ops::RangeFull> for View<D, T> {
    #[inline(always)]
    fn index_mut(&mut self, _: core::ops::RangeFull) -> &mut View<D, T> {
        self
    }
}

index_part! {
    /// `P..`: the elements from `P` on, `D - P` of them. `P` must be evidence that
    /// it is at most `D`.
    impl[P, N, R] core::ops::RangeFrom<P> => R
    where [D: NatInc + NatSub<N, Output = R>, P: Within<U0, Inc<D>> + Evidence<N = N>, N: Nat, R: Nat]
    |this, dim| {
        let start = this.start.n().value();
        // SAFETY: the evidence shows `start <= D`, and `R` is `D - start`.
        (start, unsafe { len_between(start, dim) })
    }

    /// `..P`: the first `P` elements. `P` must be evidence that it is at most
    /// `D`.
    impl[P, N] core::ops::RangeTo<P> => N
    where [D: NatInc, P: Within<U0, Inc<D>> + Evidence<N = N>, N: Nat]
    // The evidence shows the end is at most `D`.
    |this, _| { (0, this.end.n()) }

    /// `..=P`: the first `P + 1` elements. `P` must be evidence that it is less
    /// than `D`.
    impl[P, N] core::ops::RangeToInclusive<P> => Inc<N>
    where [D: Nat, P: Within<U0, D> + Evidence<N = N>, N: NatInc]
    |this, _| {
        let last = this.end.n().value();
        // SAFETY: the evidence shows `last < D`, so `last + 1` neither wraps
        // nor passes the end, and `Inc<N>` is `last + 1`.
        (0, unsafe { len_between(0, last.wrapping_add(1)) })
    }

    /// `span(a, b)`: the elements from `a` up to `b`, `b - a` of them. `b` must
    /// be evidence that it is at most `D`.
    impl[A, B, L] Span<A, B> => L
    where [D: NatInc, A: Nat, B: NatSub<A, Output = L> + Within<U0, Inc<D>>, L: Nat]
    |this, _| {
        let (start, end) = (this.start.value(), this.end.value());
        // SAFETY: `span` made sure `start <= end`, and the evidence shows
        // `end <= D`. `L` is `end - start`.
        (start, unsafe { len_between(start, end) })
    }
}

// ---------------------------------------------------------------------------
// Iterating over a view
// ---------------------------------------------------------------------------

/// Iterates over the elements by reference, as [`View::fixed_iter`] does.
impl<'r, D: Nat, T> IntoFixedIterator for &'r View<D, T> {
    type Item = &'r T;
    type COUNT = D;
    type IntoFixedIter = FixedIter<'r, D, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.fixed_iter()
    }
}

/// Iterates over the elements by mutable reference, as
/// [`View::fixed_iter_mut`] does.
impl<'r, D: Nat, T> IntoFixedIterator for &'r mut View<D, T> {
    type Item = &'r mut T;
    type COUNT = D;
    type IntoFixedIter = FixedIterMut<'r, D, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.fixed_iter_mut()
    }
}

impl<'r, D: Nat, T> IntoIterator for &'r View<D, T> {
    type Item = &'r T;
    type IntoIter = Iter<'r, D, T>;

    #[allow(unsafe_code)]
    #[inline(always)]
    fn into_iter(self) -> Iter<'r, D, T> {
        // SAFETY: the slice holds the `D` elements, borrowed for `'r`.
        unsafe { Iter::new(self.as_slice().as_ptr(), self.dim()) }
    }
}

impl<'r, D: Nat, T> IntoIterator for &'r mut View<D, T> {
    type Item = &'r mut T;
    type IntoIter = IterMut<'r, D, T>;

    #[allow(unsafe_code)]
    #[inline(always)]
    fn into_iter(self) -> IterMut<'r, D, T> {
        let dim = self.dim();
        // SAFETY: the slice holds the `D` elements, borrowed mutably for `'r`.
        unsafe { IterMut::new(self.as_mut_slice().as_mut_ptr(), dim) }
    }
}

// ---------------------------------------------------------------------------
// The iterators
// ---------------------------------------------------------------------------

/// The elements by reference, as a [`FixedIterator`] of count `D`: what
/// [`View::fixed_iter`] returns.
///
/// It holds a pointer to each end and moves them inward. The count is the
/// length, so it never checks where the elements end.
pub struct FixedIter<'a, D, T> {
    front: *const T,
    back: *const T,
    dim: D,
    borrow: PhantomData<&'a T>,
}

/// The elements by mutable reference, as a [`FixedIterator`] of count `D`:
/// what [`View::fixed_iter_mut`] returns.
/// Like [`FixedIter`], it never checks where the elements end.
pub struct FixedIterMut<'a, D, T> {
    front: *mut T,
    back: *mut T,
    dim: D,
    borrow: PhantomData<&'a mut T>,
}

// SAFETY: an `FixedIter` stands for a `&'a [T]`, and an `FixedIterMut` for a
// `&'a mut [T]`, so they can go to or be shared with another thread when
// those can, and `D` can.
#[allow(unsafe_code)]
unsafe impl<D: Send, T: Sync> Send for FixedIter<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Sync, T: Sync> Sync for FixedIter<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Send, T: Send> Send for FixedIterMut<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Sync, T: Sync> Sync for FixedIterMut<'_, D, T> {}

impl<'a, D: Nat, T> FixedIter<'a, D, T> {
    /// # Safety
    ///
    /// `cells` holds `D` elements: its length is the value of `dim`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn new(cells: &'a [T], dim: D) -> Self {
        let ends = cells.as_ptr_range();
        FixedIter {
            front: ends.start,
            back: ends.end,
            dim,
            borrow: PhantomData,
        }
    }
}

impl<'a, D: Nat, T> FixedIterMut<'a, D, T> {
    /// # Safety
    ///
    /// As for [`FixedIter::new`].
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn new(cells: &'a mut [T], dim: D) -> Self {
        let ends = cells.as_mut_ptr_range();
        FixedIterMut {
            front: ends.start,
            back: ends.end,
            dim,
            borrow: PhantomData,
        }
    }
}

// Zero cost: each step is one pointer add, with no compare against the end.
// `tests/zero_cost.rs` checks a loop over a run-time length has no panic or
// call.
// SAFETY: `count` is the stored `dim`, the length of the slice the two
// pointers came from. Each call takes one element from its end and moves that
// end inward by the size of `T`, which may be zero. The caller makes at most
// `dim` calls in all, so the ends never pass each other, and every element
// taken is one of the slice's.
#[allow(unsafe_code)]
unsafe impl<'a, D: Nat, T> FixedIterator for FixedIter<'a, D, T> {
    type Item = &'a T;
    type COUNT = D;

    #[inline(always)]
    fn count(&self) -> D {
        self.dim
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> &'a T {
        let item = self.front;
        self.front = item.wrapping_add(1);
        // SAFETY: as the impl's comment says, `item` is one of the slice's.
        unsafe { &*item }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<D: Nat, T> DoubleEndedFixedIterator for FixedIter<'_, D, T> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        self.back = self.back.wrapping_sub(1);
        // SAFETY: `back` is still at or after `front`, as for `next_unchecked`.
        unsafe { &*self.back }
    }
}

// Zero cost, as for `FixedIter`.
// SAFETY: as for `FixedIter`. Each element is given out once, so the mutable
// references never overlap.
#[allow(unsafe_code)]
unsafe impl<'a, D: Nat, T> FixedIterator for FixedIterMut<'a, D, T> {
    type Item = &'a mut T;
    type COUNT = D;

    #[inline(always)]
    fn count(&self) -> D {
        self.dim
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> &'a mut T {
        let item = self.front;
        self.front = item.wrapping_add(1);
        // SAFETY: as for `FixedIter`.
        unsafe { &mut *item }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<D: Nat, T> DoubleEndedFixedIterator for FixedIterMut<'_, D, T> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        self.back = self.back.wrapping_sub(1);
        // SAFETY: as for `FixedIter`.
        unsafe { &mut *self.back }
    }
}

impl<D: Nat, T> Clone for FixedIter<'_, D, T> {
    fn clone(&self) -> Self {
        FixedIter { ..*self }
    }
}

impl<D: Nat, T> Debug for FixedIter<'_, D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FixedIter")
            .field("dim", &self.dim)
            .finish_non_exhaustive()
    }
}

impl<D: Nat, T> Debug for FixedIterMut<'_, D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FixedIterMut")
            .field("dim", &self.dim)
            .finish_non_exhaustive()
    }
}

/// Iterates as an [`Iterator`], through [`Counted`].
impl<'a, D: Nat, T> IntoIterator for FixedIter<'a, D, T> {
    type Item = &'a T;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Self::IntoIter {
        Counted::new(self)
    }
}

/// Iterates as an [`Iterator`], through [`Counted`].
impl<'a, D: Nat, T> IntoIterator for FixedIterMut<'a, D, T> {
    type Item = &'a mut T;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Self::IntoIter {
        Counted::new(self)
    }
}

/// The elements by reference, as an [`Iterator`]: what `&View` and `&Array`
/// iterate with.
///
/// It holds a pointer to the first element, the length `dim`, and how many
/// elements it has taken from each end. For a static `D`, `dim` takes no
/// space, and the end check compares with a constant.
pub struct Iter<'a, D, T> {
    first: *const T,
    front: usize,
    back: usize,
    dim: D,
    borrow: PhantomData<&'a T>,
}

/// The elements by mutable reference, as an [`Iterator`]: what `&mut View`
/// and `&mut Array` iterate with. See [`Iter`].
pub struct IterMut<'a, D, T> {
    first: *mut T,
    front: usize,
    back: usize,
    dim: D,
    borrow: PhantomData<&'a mut T>,
}

// SAFETY: as for `FixedIter` and `FixedIterMut`.
#[allow(unsafe_code)]
unsafe impl<D: Send, T: Sync> Send for Iter<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Sync, T: Sync> Sync for Iter<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Send, T: Send> Send for IterMut<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Sync, T: Sync> Sync for IterMut<'_, D, T> {}

impl<D: Nat, T> Iter<'_, D, T> {
    /// # Safety
    ///
    /// `first` points to `dim` elements in a row, borrowed for `'a`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn new(first: *const T, dim: D) -> Self {
        Iter {
            first,
            front: 0,
            back: 0,
            dim,
            borrow: PhantomData,
        }
    }
}

impl<D: Nat, T> IterMut<'_, D, T> {
    /// # Safety
    ///
    /// `first` points to `dim` elements in a row, borrowed mutably for `'a`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn new(first: *mut T, dim: D) -> Self {
        IterMut {
            first,
            front: 0,
            back: 0,
            dim,
            borrow: PhantomData,
        }
    }
}

// The elements not yet taken are those from `front` up to `dim - back`. Each
// call takes one from its end, only while `front + back < dim`, so the two ends
// never meet, and each element is given out once.
macro_rules! element_iterator {
    ($name:ident, $item:ty, $as_ref:ident) => {
        impl<'a, D: Nat, T> Iterator for $name<'a, D, T> {
            type Item = $item;

            #[allow(unsafe_code)]
            #[inline]
            fn next(&mut self) -> Option<$item> {
                if self.front + self.back < self.dim.value() {
                    let index = self.front;
                    self.front = index + 1;
                    // SAFETY: `index` is below `dim - back`: an element not
                    // given out yet.
                    Some(unsafe { $as_ref!(self.first.add(index)) })
                } else {
                    None
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                let left = self.dim.value() - self.front - self.back;
                (left, Some(left))
            }
        }

        impl<D: Nat, T> DoubleEndedIterator for $name<'_, D, T> {
            #[allow(unsafe_code)]
            #[inline]
            fn next_back(&mut self) -> Option<Self::Item> {
                if self.front + self.back < self.dim.value() {
                    self.back += 1;
                    // SAFETY: `dim - back` is at least `front`: an element
                    // not given out yet.
                    Some(unsafe { $as_ref!(self.first.add(self.dim.value() - self.back)) })
                } else {
                    None
                }
            }
        }

        impl<D: Nat, T> ExactSizeIterator for $name<'_, D, T> {}

        impl<D: Nat, T> core::iter::FusedIterator for $name<'_, D, T> {}

        impl<D: Nat, T> Debug for $name<'_, D, T> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct(stringify!($name))
                    .field("dim", &self.dim)
                    .field("front", &self.front)
                    .field("back", &self.back)
                    .finish_non_exhaustive()
            }
        }
    };
}

macro_rules! shared {
    ($ptr:expr) => {
        &*$ptr
    };
}

macro_rules! unique {
    ($ptr:expr) => {
        &mut *$ptr
    };
}

element_iterator!(Iter, &'a T, shared);
element_iterator!(IterMut, &'a mut T, unique);

impl<D: Nat, T> Clone for Iter<'_, D, T> {
    fn clone(&self) -> Self {
        Iter { ..*self }
    }
}
