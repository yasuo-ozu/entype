//! Borrowed arrays, [`ArrayRef`] and [`ArrayMut`], what indexes them, and the
//! iterators over their elements. None of this needs an allocator: a view is
//! a pointer and the number of its length.

use crate::algebra::{Inc, NatInc, NatSub, U0, U1};
use crate::iter::{Counted, DoubleEndedFixedIterator, FixedIterator, IntoFixedIterator};
use crate::nat::Nat;
use crate::proof::{Evidence, Side, Within};
use core::fmt::{self, Debug};
use core::marker::PhantomData;

// ---------------------------------------------------------------------------
// The views
// ---------------------------------------------------------------------------

/// `D` elements of `T` borrowed for `'r`, as `&'r [T]` borrows a slice. The
/// length is in the type, so for a static `D` this is one pointer.
///
/// `array.get(..)` makes one, from an [`Array`]. It derefs to a slice, takes evidence
/// with `[]`, and [`get`](Self::get) takes evidence or a range.
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// use entype::algebra::{U0, U1, U2, U3, U5, Z};
/// use entype::array::{Array, span};
/// use entype::iter::{FixedIterator, range};
///
/// let a: Array<U5, usize> = range(Z, U5).collect();
/// let r = a.get(..);
/// assert_eq!(r[U1], 1); // the types show `1 < 5`: no bounds check
/// let tail = r.get(U2..); // an `ArrayRef` of length `5 - 2`
/// assert_eq!((*tail.get(U0), tail.dim()), (2, U3));
/// assert_eq!(*r.get(span(U1, U3)), [1, 2]);
/// # }
/// ```
#[doc = "[`Array`]: crate::array::Array"]
pub struct ArrayRef<'r, D: Nat, T> {
    ptr: *const T,
    dim: D,
    borrow: PhantomData<&'r T>,
}

/// `D` elements of `T` borrowed mutably for `'r`, as `&'r mut [T]` borrows a
/// slice. The length is in the type, so for a static `D` this is one
/// pointer.
///
/// `array.get_mut(..)` makes one, from an [`Array`]. It derefs to a mutable slice, takes
/// evidence with `[]`, and [`get`](Self::get) takes evidence or a range.
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// use entype::algebra::{U0, U2, U5, Z};
/// use entype::array::Array;
/// use entype::iter::{FixedIterator, range};
///
/// let mut a: Array<U5, usize> = range(Z, U5).collect();
/// let (mut head, mut tail) = a.get_mut(..).split_at(U2);
/// head[U0] = 10;
/// *tail.get_mut(U2) += 100;
/// tail.get_mut(..U2)[U0] = 0;
/// assert_eq!(*a, [10, 1, 0, 3, 104]);
/// # }
/// ```
#[doc = "[`Array`]: crate::array::Array"]
pub struct ArrayMut<'r, D: Nat, T> {
    ptr: *mut T,
    dim: D,
    borrow: PhantomData<&'r mut T>,
}

// SAFETY: an `ArrayRef` is a `&'r [T]` with its length in `D`, and an
// `ArrayMut` a `&'r mut [T]`, so they can go to another thread, or be shared
// with one, when those slices and `D` can.
#[allow(unsafe_code)]
unsafe impl<D: Nat + Send, T: Sync> Send for ArrayRef<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Nat + Sync, T: Sync> Sync for ArrayRef<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Nat + Send, T: Send> Send for ArrayMut<'_, D, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<D: Nat + Sync, T: Sync> Sync for ArrayMut<'_, D, T> {}

impl<D: Nat, T> Clone for ArrayRef<'_, D, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<D: Nat, T> Copy for ArrayRef<'_, D, T> {}

impl<'r, D: Nat, T> ArrayRef<'r, D, T> {
    /// # Safety
    ///
    /// For `'r`, `ptr` points to `dim` elements of `T` in a row, which nothing
    /// writes, as for [`core::slice::from_raw_parts`].
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn from_raw_parts(ptr: *const T, dim: D) -> Self {
        ArrayRef {
            ptr,
            dim,
            borrow: PhantomData,
        }
    }

    /// Returns the length, as a number of type `D`.
    pub fn dim(&self) -> D {
        self.dim
    }

    /// Returns an element or a part, borrowed for all of `'r`: what `index`
    /// gives. See [`ArrayIndex`].
    pub fn get<I: ArrayIndex<D, T>>(&self, index: I) -> I::Output<'r> {
        index.get(*self)
    }

    /// The first element, borrowed for all of `'r`. As for
    /// [`Array::first`](crate::array::Array::first), it compiles only where the types prove `D >= 1`, so
    /// there is no check at run time.
    #[allow(unsafe_code)]
    pub fn first(&self) -> &'r T
    where
        D: NatSub<U1>,
    {
        // SAFETY: the types prove `D >= 1`, so element 0 is there.
        unsafe { self.cells().get_unchecked(0) }
    }

    /// The last element, borrowed for all of `'r`. See
    /// [`first`](Self::first).
    #[allow(unsafe_code)]
    pub fn last(&self) -> &'r T
    where
        D: NatSub<U1>,
    {
        let cells = self.cells();
        // SAFETY: the types prove `D >= 1`, so element `D - 1` is there.
        unsafe { cells.get_unchecked(cells.len().wrapping_sub(1)) }
    }

    /// Splits this into the first `i` elements and the rest. `i` must be
    /// evidence that it is at most `D`, as for
    /// `Array::split_at`.
    #[allow(clippy::type_complexity)]
    pub fn split_at<P, N, R>(self, i: P) -> (ArrayRef<'r, N, T>, ArrayRef<'r, R, T>)
    where
        D: NatInc + NatSub<N, Output = R>,
        P: Within<U0, Inc<D>> + Evidence<N = N>,
        N: Nat,
        R: Nat,
    {
        (self.get(..i), self.get(i..))
    }

    /// Iterates over the elements by reference, as
    /// `Array::fixed_iter` does.
    #[allow(unsafe_code)]
    pub fn fixed_iter(&self) -> Iter<'r, D, T> {
        let cells: &'r [T] = self.cells();
        // SAFETY: the slice has the `D` elements.
        unsafe { Iter::new(cells, self.dim) }
    }

    /// The elements, borrowed for all of `'r`.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn cells(&self) -> &'r [T] {
        // SAFETY: `ptr` points to `D` elements that this borrows for `'r`.
        unsafe { core::slice::from_raw_parts(self.ptr, self.dim.value()) }
    }
}

impl<'r, D: Nat, T> ArrayMut<'r, D, T> {
    /// # Safety
    ///
    /// For `'r`, `ptr` points to `dim` elements of `T` in a row, which nothing
    /// else reads or writes, as for [`core::slice::from_raw_parts_mut`].
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn from_raw_parts(ptr: *mut T, dim: D) -> Self {
        ArrayMut {
            ptr,
            dim,
            borrow: PhantomData,
        }
    }

    /// Returns the length, as a number of type `D`.
    pub fn dim(&self) -> D {
        self.dim
    }

    /// Borrows the same elements again, for a shorter time, as `&mut *r` does
    /// for a `&mut [T]`.
    #[allow(unsafe_code)]
    pub fn reborrow(&mut self) -> ArrayMut<'_, D, T> {
        // SAFETY: the result borrows `self` mutably, so while it lives, the
        // elements are its alone.
        unsafe { ArrayMut::from_raw_parts(self.ptr, self.dim) }
    }

    /// Borrows the same elements, shared, for a shorter time.
    #[allow(unsafe_code)]
    pub fn as_array_ref(&self) -> ArrayRef<'_, D, T> {
        // SAFETY: the result borrows `self`, so nothing writes the elements
        // while it lives.
        unsafe { ArrayRef::from_raw_parts(self.ptr, self.dim) }
    }

    /// Returns an element or a part: what `index` gives. See
    /// [`ArrayIndex`].
    pub fn get<I: ArrayIndex<D, T>>(&self, index: I) -> I::Output<'_> {
        index.get(self.as_array_ref())
    }

    /// Returns an element or a part, mutably: what `index` gives. See
    /// [`ArrayIndex`].
    pub fn get_mut<I: ArrayIndex<D, T>>(&mut self, index: I) -> I::OutputMut<'_> {
        index.get_mut(self.reborrow())
    }

    /// The first element. As for [`Array::first`](crate::array::Array::first), it compiles only where
    /// the types prove `D >= 1`, so there is no check at run time.
    #[allow(unsafe_code)]
    pub fn first(&self) -> &T
    where
        D: NatSub<U1>,
    {
        // SAFETY: the types prove `D >= 1`, so element 0 is there.
        unsafe { (**self).get_unchecked(0) }
    }

    /// The first element, mutably. See [`first`](Self::first).
    #[allow(unsafe_code)]
    pub fn first_mut(&mut self) -> &mut T
    where
        D: NatSub<U1>,
    {
        // SAFETY: as for `first`.
        unsafe { (**self).get_unchecked_mut(0) }
    }

    /// The last element. See [`first`](Self::first).
    #[allow(unsafe_code)]
    pub fn last(&self) -> &T
    where
        D: NatSub<U1>,
    {
        // SAFETY: the types prove `D >= 1`, so element `D - 1` is there.
        unsafe { (**self).get_unchecked(self.len().wrapping_sub(1)) }
    }

    /// The last element, mutably. See [`first`](Self::first).
    #[allow(unsafe_code)]
    pub fn last_mut(&mut self) -> &mut T
    where
        D: NatSub<U1>,
    {
        let last = self.len().wrapping_sub(1);
        // SAFETY: as for `last`.
        unsafe { (**self).get_unchecked_mut(last) }
    }

    /// Splits this into the first `i` elements and the rest, both borrowed
    /// for `'r`. `i` must be evidence that it is at most `D`, as for
    /// `Array::split_at`.
    #[allow(clippy::type_complexity, unsafe_code)]
    pub fn split_at<P, N, R>(self, i: P) -> (ArrayMut<'r, N, T>, ArrayMut<'r, R, T>)
    where
        D: NatInc + NatSub<N, Output = R>,
        P: Within<U0, Inc<D>> + Evidence<N = N>,
        N: Nat,
        R: Nat,
    {
        // SAFETY: the two parts do not overlap, and this is used up here, so
        // each part borrows its elements alone for `'r`.
        let other = unsafe { ArrayMut::from_raw_parts(self.ptr, self.dim) };
        (
            ArrayIndex::get_mut(..i, self),
            ArrayIndex::get_mut(i.., other),
        )
    }

    /// Iterates over the elements by reference, as
    /// `Array::fixed_iter` does.
    #[allow(unsafe_code)]
    pub fn fixed_iter(&self) -> Iter<'_, D, T> {
        // SAFETY: the slice has the `D` elements.
        unsafe { Iter::new(self, self.dim) }
    }

    /// Iterates over the elements by mutable reference, as
    /// `Array::fixed_iter_mut` does.
    #[allow(unsafe_code)]
    pub fn fixed_iter_mut(&mut self) -> IterMut<'_, D, T> {
        let dim = self.dim;
        // SAFETY: the slice has the `D` elements.
        unsafe { IterMut::new(self, dim) }
    }

    /// The elements, borrowed mutably for all of `'r`.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn into_cells(self) -> &'r mut [T] {
        // SAFETY: `ptr` points to `D` elements that this borrows mutably for
        // `'r`, and this is used up here.
        unsafe { core::slice::from_raw_parts_mut(self.ptr, self.dim.value()) }
    }
}

/// Gives the elements as a slice.
impl<D: Nat, T> core::ops::Deref for ArrayRef<'_, D, T> {
    type Target = [T];

    #[inline(always)]
    fn deref(&self) -> &[T] {
        self.cells()
    }
}

/// Gives the elements as a slice.
impl<D: Nat, T> core::ops::Deref for ArrayMut<'_, D, T> {
    type Target = [T];

    #[inline(always)]
    #[allow(unsafe_code)]
    fn deref(&self) -> &[T] {
        // SAFETY: `ptr` points to `D` elements that this borrows.
        unsafe { core::slice::from_raw_parts(self.ptr, self.dim.value()) }
    }
}

/// Gives the elements as a mutable slice.
impl<D: Nat, T> core::ops::DerefMut for ArrayMut<'_, D, T> {
    #[inline(always)]
    #[allow(unsafe_code)]
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: `ptr` points to `D` elements that this borrows mutably.
        unsafe { core::slice::from_raw_parts_mut(self.ptr, self.dim.value()) }
    }
}

impl<D: Nat, T: Debug> Debug for ArrayRef<'_, D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<D: Nat, T: Debug> Debug for ArrayMut<'_, D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

// ---------------------------------------------------------------------------
// `[]`: an element by evidence
// ---------------------------------------------------------------------------

/// The element of `cells` at `index`, which is evidence that it is less than
/// `D`.
///
/// # Safety
///
/// `cells` holds the `D` elements of an array.
#[allow(unsafe_code)]
#[inline(always)]
pub(crate) unsafe fn at_proven<D: Nat, T, P: Within<U0, D>>(cells: &[T], index: P) -> &T {
    let i = index.n().to_usize();
    debug_assert!(i < cells.len());
    // SAFETY: `Within` is sealed, so `index` is a proof checked at run time
    // that its number or index is below a bound that `NatCmp` puts at or below
    // `D`, or a number whose type `NatCmp` puts below `D`. Those comparisons
    // are true: `Nat` is sealed, and each static number has one type (`D0`
    // needs a tail that is not zero). Every number of type `D` holds the
    // length, which is the length of `cells`. So `i` is less than it.
    unsafe { cells.get_unchecked(i) }
}

/// The element of `cells` at `index`, mutably. See [`at_proven`].
///
/// # Safety
///
/// As for [`at_proven`].
#[allow(unsafe_code)]
#[inline(always)]
pub(crate) unsafe fn at_proven_mut<D: Nat, T, P: Within<U0, D>>(
    cells: &mut [T],
    index: P,
) -> &mut T {
    let i = index.n().to_usize();
    debug_assert!(i < cells.len());
    // SAFETY: as for `at_proven`.
    unsafe { cells.get_unchecked_mut(i) }
}

/// Indexes the elements by evidence that the index is less than `D`, a
/// [`Within<U0, D>`]: a proof `InRange`, or a number whose type is less than
/// `D`. There is no check at run time.
impl<D, T, P> core::ops::Index<P> for ArrayRef<'_, D, T>
where
    D: Nat,
    P: Within<U0, D>,
{
    type Output = T;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn index(&self, index: P) -> &T {
        // SAFETY: the slice holds the `D` elements.
        unsafe { at_proven::<D, T, P>(self, index) }
    }
}

/// Indexes the elements as for [`ArrayRef`]. There is no check at run time.
impl<D, T, P> core::ops::Index<P> for ArrayMut<'_, D, T>
where
    D: Nat,
    P: Within<U0, D>,
{
    type Output = T;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn index(&self, index: P) -> &T {
        // SAFETY: the slice holds the `D` elements.
        unsafe { at_proven::<D, T, P>(self, index) }
    }
}

impl<D, T, P> core::ops::IndexMut<P> for ArrayMut<'_, D, T>
where
    D: Nat,
    P: Within<U0, D>,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    fn index_mut(&mut self, index: P) -> &mut T {
        // SAFETY: the slice holds the `D` elements.
        unsafe { at_proven_mut::<D, T, P>(self, index) }
    }
}

// ---------------------------------------------------------------------------
// `get`: an element by evidence, or a part
// ---------------------------------------------------------------------------

/// What [`ArrayRef::get`] and [`ArrayMut::get`] take, for a view of length
/// `D`. None is checked at run time:
///
/// - Evidence that the index is less than `D`, a [`Within<U0, D>`]. It gives
///   a reference to that element.
/// - `..`, `P..`, `..P` and `..=P`, with `P` evidence of a number, and
///   [`span`]`(a, b)`. Each gives a view of that part, whose length is worked
///   out by type: `..P` is `P` long, and `P..` is `D - P` long.
#[diagnostic::on_unimplemented(
    message = "a view of length `{D}` cannot `get` by `{Self}`",
    label = "not an index or a part of this view",
    note = "`get` takes evidence that an index is less than `D`, or `..`, `P..`, `..P`, `..=P` or `span(a, b)` with numbers or proofs whose types put them within `D`"
)]
pub trait ArrayIndex<D: Nat, T> {
    /// What `get` gives on an [`ArrayRef`]: `&'r T`, or an `ArrayRef`.
    type Output<'r>
    where
        T: 'r;

    /// What `get` gives on an [`ArrayMut`]: `&'r mut T`, or an `ArrayMut`.
    type OutputMut<'r>
    where
        T: 'r;

    #[doc(hidden)]
    fn get<'r>(self, view: ArrayRef<'r, D, T>) -> Self::Output<'r>;

    #[doc(hidden)]
    fn get_mut<'r>(self, view: ArrayMut<'r, D, T>) -> Self::OutputMut<'r>;
}

/// An element, by evidence that its index is less than `D`, a
/// [`Within<U0, D>`]. There is no bounds check.
// Errors name the indexing, not the evidence inside.
#[diagnostic::do_not_recommend]
impl<D: Nat, T, P: Within<U0, D>> ArrayIndex<D, T> for P {
    type Output<'r>
        = &'r T
    where
        T: 'r;
    type OutputMut<'r>
        = &'r mut T
    where
        T: 'r;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get<'r>(self, view: ArrayRef<'r, D, T>) -> &'r T {
        // SAFETY: the view's elements are its `D` elements.
        unsafe { at_proven::<D, T, P>(view.cells(), self) }
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get_mut<'r>(self, view: ArrayMut<'r, D, T>) -> &'r mut T {
        // SAFETY: as for `get`.
        unsafe { at_proven_mut::<D, T, P>(view.into_cells(), self) }
    }
}

/// The part of `len` elements from `start`, as a view of either kind.
///
/// # Safety
///
/// `start + len` is at most the length of the view at `ptr`.
#[allow(unsafe_code)]
#[inline(always)]
unsafe fn part<'r, T, L: Nat>(ptr: *const T, start: usize, len: L) -> ArrayRef<'r, L, T> {
    // SAFETY: the caller keeps the part within the view, which borrows it.
    unsafe { ArrayRef::from_raw_parts(ptr.wrapping_add(start), len) }
}

/// As [`part`], mutably.
///
/// # Safety
///
/// As for [`part`].
#[allow(unsafe_code)]
#[inline(always)]
unsafe fn part_mut<'r, T, L: Nat>(ptr: *mut T, start: usize, len: L) -> ArrayMut<'r, L, T> {
    // SAFETY: as for `part`.
    unsafe { ArrayMut::from_raw_parts(ptr.wrapping_add(start), len) }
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

/// `..`: the whole view.
impl<D: Nat, T> ArrayIndex<D, T> for core::ops::RangeFull {
    type Output<'r>
        = ArrayRef<'r, D, T>
    where
        T: 'r;
    type OutputMut<'r>
        = ArrayMut<'r, D, T>
    where
        T: 'r;

    #[inline(always)]
    fn get<'r>(self, view: ArrayRef<'r, D, T>) -> ArrayRef<'r, D, T> {
        view
    }

    #[inline(always)]
    fn get_mut<'r>(self, view: ArrayMut<'r, D, T>) -> ArrayMut<'r, D, T> {
        view
    }
}

/// `P..`: the elements from `P` on, `D - P` of them. `P` must be evidence that
/// it is at most `D`.
impl<D, T, P, N, R> ArrayIndex<D, T> for core::ops::RangeFrom<P>
where
    D: NatInc + NatSub<N, Output = R>,
    P: Within<U0, Inc<D>> + Evidence<N = N>,
    N: Nat,
    R: Nat,
{
    type Output<'r>
        = ArrayRef<'r, R, T>
    where
        T: 'r;
    type OutputMut<'r>
        = ArrayMut<'r, R, T>
    where
        T: 'r;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get<'r>(self, view: ArrayRef<'r, D, T>) -> ArrayRef<'r, R, T> {
        let (start, end) = (self.start.n().value(), view.dim.value());
        // SAFETY: the evidence shows `start <= D`, and `R` is `D - start`.
        unsafe { part(view.ptr, start, len_between(start, end)) }
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get_mut<'r>(self, view: ArrayMut<'r, D, T>) -> ArrayMut<'r, R, T> {
        let (start, end) = (self.start.n().value(), view.dim.value());
        // SAFETY: as for `get`.
        unsafe { part_mut(view.ptr, start, len_between(start, end)) }
    }
}

/// `..P`: the first `P` elements. `P` must be evidence that it is at most
/// `D`.
impl<D, T, P, N> ArrayIndex<D, T> for core::ops::RangeTo<P>
where
    D: NatInc,
    P: Within<U0, Inc<D>> + Evidence<N = N>,
    N: Nat,
{
    type Output<'r>
        = ArrayRef<'r, N, T>
    where
        T: 'r;
    type OutputMut<'r>
        = ArrayMut<'r, N, T>
    where
        T: 'r;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get<'r>(self, view: ArrayRef<'r, D, T>) -> ArrayRef<'r, N, T> {
        // SAFETY: the evidence shows the end is at most `D`.
        unsafe { part(view.ptr, 0, self.end.n()) }
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get_mut<'r>(self, view: ArrayMut<'r, D, T>) -> ArrayMut<'r, N, T> {
        // SAFETY: as for `get`.
        unsafe { part_mut(view.ptr, 0, self.end.n()) }
    }
}

/// `..=P`: the first `P + 1` elements. `P` must be evidence that it is less
/// than `D`.
impl<D, T, P, N> ArrayIndex<D, T> for core::ops::RangeToInclusive<P>
where
    D: Nat,
    P: Within<U0, D> + Evidence<N = N>,
    N: NatInc,
{
    type Output<'r>
        = ArrayRef<'r, Inc<N>, T>
    where
        T: 'r;
    type OutputMut<'r>
        = ArrayMut<'r, Inc<N>, T>
    where
        T: 'r;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get<'r>(self, view: ArrayRef<'r, D, T>) -> ArrayRef<'r, Inc<N>, T> {
        let last = self.end.n().value();
        // SAFETY: the evidence shows `last < D`, so `last + 1` neither wraps
        // nor passes the end, and `Inc<N>` is `last + 1`.
        unsafe { part(view.ptr, 0, len_between(0, last.wrapping_add(1))) }
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get_mut<'r>(self, view: ArrayMut<'r, D, T>) -> ArrayMut<'r, Inc<N>, T> {
        let last = self.end.n().value();
        // SAFETY: as for `get`.
        unsafe { part_mut(view.ptr, 0, len_between(0, last.wrapping_add(1))) }
    }
}

/// The elements from `start` up to `end`, for [`ArrayRef::get`] and
/// [`ArrayMut::get`]: `span(U1, U3)` is elements 1 and 2. `end - start` must
/// be a number by type, so `start <= end`. The part is `end - start` long.
pub fn span<A: Nat, B: NatSub<A>>(start: A, end: B) -> Span<A, B> {
    Span { start, end }
}

/// A part from one number up to another: what [`span`] makes.
#[derive(Clone, Copy, Debug)]
pub struct Span<A, B> {
    start: A,
    end: B,
}

/// `span(a, b)`: the elements from `a` up to `b`, `b - a` of them. `b` must
/// be evidence that it is at most `D`.
impl<D, T, A, B, L> ArrayIndex<D, T> for Span<A, B>
where
    D: NatInc,
    A: Nat,
    B: NatSub<A, Output = L> + Within<U0, Inc<D>>,
    L: Nat,
{
    type Output<'r>
        = ArrayRef<'r, L, T>
    where
        T: 'r;
    type OutputMut<'r>
        = ArrayMut<'r, L, T>
    where
        T: 'r;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get<'r>(self, view: ArrayRef<'r, D, T>) -> ArrayRef<'r, L, T> {
        let (start, end) = (self.start.value(), self.end.value());
        // SAFETY: `span` made sure `start <= end`, and the evidence shows
        // `end <= D`. `L` is `end - start`.
        unsafe { part(view.ptr, start, len_between(start, end)) }
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    fn get_mut<'r>(self, view: ArrayMut<'r, D, T>) -> ArrayMut<'r, L, T> {
        let (start, end) = (self.start.value(), self.end.value());
        // SAFETY: as for `get`.
        unsafe { part_mut(view.ptr, start, len_between(start, end)) }
    }
}

// ---------------------------------------------------------------------------
// Iterating over the views
// ---------------------------------------------------------------------------

/// Iterates over the elements by reference, for all of `'r`.
impl<'r, D: Nat, T> IntoFixedIterator for ArrayRef<'r, D, T> {
    type Item = &'r T;
    type COUNT = D;
    type IntoFixedIter = Iter<'r, D, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.fixed_iter()
    }
}

/// Iterates over the elements by reference, for all of `'r`, as the view
/// itself does.
impl<'r, D: Nat, T> IntoFixedIterator for &ArrayRef<'r, D, T> {
    type Item = &'r T;
    type COUNT = D;
    type IntoFixedIter = Iter<'r, D, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.fixed_iter()
    }
}

/// Iterates over the elements by mutable reference, for all of `'r`.
impl<'r, D: Nat, T> IntoFixedIterator for ArrayMut<'r, D, T> {
    type Item = &'r mut T;
    type COUNT = D;
    type IntoFixedIter = IterMut<'r, D, T>;

    #[inline(always)]
    #[allow(unsafe_code)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        let dim = self.dim;
        // SAFETY: the slice has the `D` elements.
        unsafe { IterMut::new(self.into_cells(), dim) }
    }
}

/// Iterates over the elements by reference, as [`ArrayMut::fixed_iter`] does.
impl<'a, D: Nat, T> IntoFixedIterator for &'a ArrayMut<'_, D, T> {
    type Item = &'a T;
    type COUNT = D;
    type IntoFixedIter = Iter<'a, D, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.fixed_iter()
    }
}

/// Iterates over the elements by mutable reference, as
/// [`ArrayMut::fixed_iter_mut`] does.
impl<'a, D: Nat, T> IntoFixedIterator for &'a mut ArrayMut<'_, D, T> {
    type Item = &'a mut T;
    type COUNT = D;
    type IntoFixedIter = IterMut<'a, D, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.fixed_iter_mut()
    }
}

impl<'r, D: Nat, T> IntoIterator for ArrayRef<'r, D, T> {
    type Item = &'r T;
    type IntoIter = core::slice::Iter<'r, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.cells().iter()
    }
}

impl<'r, D: Nat, T> IntoIterator for &ArrayRef<'r, D, T> {
    type Item = &'r T;
    type IntoIter = core::slice::Iter<'r, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.cells().iter()
    }
}

impl<'r, D: Nat, T> IntoIterator for ArrayMut<'r, D, T> {
    type Item = &'r mut T;
    type IntoIter = core::slice::IterMut<'r, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.into_cells().iter_mut()
    }
}

impl<'a, D: Nat, T> IntoIterator for &'a ArrayMut<'_, D, T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        <[T]>::iter(self)
    }
}

impl<'a, D: Nat, T> IntoIterator for &'a mut ArrayMut<'_, D, T> {
    type Item = &'a mut T;
    type IntoIter = core::slice::IterMut<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        <[T]>::iter_mut(self)
    }
}

// ---------------------------------------------------------------------------
// The iterators
// ---------------------------------------------------------------------------

/// The elements by reference, as a [`FixedIterator`] of count `D`: what
/// [`ArrayRef::fixed_iter`] and `Array::fixed_iter` return.
///
/// It holds a pointer to each end and moves them inward. The count is the
/// length, so it never checks where the elements end.
pub struct Iter<'a, D, T> {
    front: *const T,
    back: *const T,
    dim: D,
    borrow: PhantomData<&'a T>,
}

/// The elements by mutable reference, as a [`FixedIterator`] of count `D`:
/// what [`ArrayMut::fixed_iter_mut`] and `Array::fixed_iter_mut` return.
/// Like [`Iter`], it never checks where the elements end.
pub struct IterMut<'a, D, T> {
    front: *mut T,
    back: *mut T,
    dim: D,
    borrow: PhantomData<&'a mut T>,
}

// SAFETY: an `Iter` stands for a `&'a [T]`, and an `IterMut` for a
// `&'a mut [T]`, so they can go to or be shared with another thread when
// those can, and `D` can.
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

impl<'a, D: Nat, T> Iter<'a, D, T> {
    /// # Safety
    ///
    /// `cells` holds `D` elements: its length is the value of `dim`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn new(cells: &'a [T], dim: D) -> Self {
        let ends = cells.as_ptr_range();
        Iter {
            front: ends.start,
            back: ends.end,
            dim,
            borrow: PhantomData,
        }
    }
}

impl<'a, D: Nat, T> IterMut<'a, D, T> {
    /// # Safety
    ///
    /// As for [`Iter::new`].
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn new(cells: &'a mut [T], dim: D) -> Self {
        let ends = cells.as_mut_ptr_range();
        IterMut {
            front: ends.start,
            back: ends.end,
            dim,
            borrow: PhantomData,
        }
    }
}

// SAFETY: `count` is the stored `dim`, the number of elements between the two
// pointers. Each call takes one element from its end and moves that end
// inward. The caller makes at most `dim` calls in all, so the ends never pass
// each other, and every element taken is one of the array's.
#[allow(unsafe_code)]
unsafe impl<'a, D: Nat, T> FixedIterator for Iter<'a, D, T> {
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
        // SAFETY: `item` is before `back`, as the impl's comment says.
        unsafe { &*item }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<D: Nat, T> DoubleEndedFixedIterator for Iter<'_, D, T> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        self.back = self.back.wrapping_sub(1);
        // SAFETY: `back` is still at or after `front`, as for `next_unchecked`.
        unsafe { &*self.back }
    }
}

// SAFETY: as for `Iter`. Each element is given out once, so the mutable
// references never overlap.
#[allow(unsafe_code)]
unsafe impl<'a, D: Nat, T> FixedIterator for IterMut<'a, D, T> {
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
        // SAFETY: as for `Iter`.
        unsafe { &mut *item }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<D: Nat, T> DoubleEndedFixedIterator for IterMut<'_, D, T> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        self.back = self.back.wrapping_sub(1);
        // SAFETY: as for `Iter`.
        unsafe { &mut *self.back }
    }
}

impl<D: Nat, T> Clone for Iter<'_, D, T> {
    fn clone(&self) -> Self {
        Iter { ..*self }
    }
}

impl<D: Nat, T> Debug for Iter<'_, D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Iter")
            .field("dim", &self.dim)
            .finish_non_exhaustive()
    }
}

impl<D: Nat, T> Debug for IterMut<'_, D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IterMut")
            .field("dim", &self.dim)
            .finish_non_exhaustive()
    }
}

/// Iterates as an [`Iterator`], through [`Counted`].
impl<'a, D: Nat, T> IntoIterator for Iter<'a, D, T> {
    type Item = &'a T;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Self::IntoIter {
        Counted::new(self)
    }
}

/// Iterates as an [`Iterator`], through [`Counted`].
impl<'a, D: Nat, T> IntoIterator for IterMut<'a, D, T> {
    type Item = &'a mut T;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Self::IntoIter {
        Counted::new(self)
    }
}
