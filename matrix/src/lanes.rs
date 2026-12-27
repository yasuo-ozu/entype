//! [`Lanes`] and [`LanesMut`]: the rows or the columns of a matrix, as views.
//! [`RowViews`] and [`RowViewsMut`]: the rows of a [`RowMajor`], as `View`s.
//!
//! [`RowMajor`]: crate::RowMajor

use crate::axis::{Cols, Rows};
use crate::{Matrix, MatrixView, MatrixViewMut, cells};
use core::marker::PhantomData;
use entype::algebra::U1;
use entype::array::View;
use entype::iter::{Counted, FixedIterator};
use entype::nat::Nat;

/// The views of the rows of a [`MatrixView`], for `A` = [`Rows`], or of its
/// columns, for `A` = [`Cols`], in order: what `rows` and `cols` of a view
/// return, and [`RowMajorView::cols`](crate::RowMajorView::cols).
pub struct Lanes<'a, R: Nat, C: Nat, T, A> {
    view: MatrixView<'a, R, C, T>,
    next: usize,
    axis: PhantomData<A>,
}

impl<'a, R: Nat, C: Nat, T, A> Lanes<'a, R, C, T, A> {
    #[inline(always)]
    pub(crate) fn new(view: MatrixView<'a, R, C, T>) -> Self {
        Lanes {
            view,
            next: 0,
            axis: PhantomData,
        }
    }
}

// SAFETY: the count is the number of rows, and the `k`th call returns row
// `k`, which is in range for the first `R` calls.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> FixedIterator for Lanes<'a, R, C, T, Rows> {
    type Item = MatrixView<'a, U1, C, T>;
    type COUNT = R;

    #[inline(always)]
    fn count(&self) -> R {
        self.view.nrows()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let row = self.next;
        self.next += 1;
        // SAFETY: the caller takes at most `R` items, so `row` is below the
        // number of rows.
        unsafe { self.view.block(row, 0, U1, self.view.ncols()) }
    }
}

// SAFETY: as for the rows.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> FixedIterator for Lanes<'a, R, C, T, Cols> {
    type Item = MatrixView<'a, R, U1, T>;
    type COUNT = C;

    #[inline(always)]
    fn count(&self) -> C {
        self.view.ncols()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let column = self.next;
        self.next += 1;
        // SAFETY: as for the rows.
        unsafe { self.view.block(0, column, self.view.nrows(), U1) }
    }
}

/// The mutable views of the rows or the columns of a [`MatrixViewMut`], in
/// order: what `rows_mut` and `cols_mut` return. See [`Lanes`].
pub struct LanesMut<'a, R: Nat, C: Nat, T, A> {
    view: MatrixViewMut<'a, R, C, T>,
    next: usize,
    axis: PhantomData<A>,
}

impl<'a, R: Nat, C: Nat, T, A> LanesMut<'a, R, C, T, A> {
    #[inline(always)]
    pub(crate) fn new(view: MatrixViewMut<'a, R, C, T>) -> Self {
        LanesMut {
            view,
            next: 0,
            axis: PhantomData,
        }
    }
}

// SAFETY: as for `Lanes`.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> FixedIterator for LanesMut<'a, R, C, T, Rows> {
    type Item = MatrixViewMut<'a, U1, C, T>;
    type COUNT = R;

    #[inline(always)]
    fn count(&self) -> R {
        self.view.nrows()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let row = self.next;
        self.next += 1;
        // SAFETY: `row` is in range, as for `Lanes`. The view is borrowed
        // mutably for `'a`, and each row is taken once, so the views are of
        // disjoint blocks.
        unsafe { self.view.block(row, 0, U1, self.view.ncols()) }
    }
}

// SAFETY: as for the rows.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> FixedIterator for LanesMut<'a, R, C, T, Cols> {
    type Item = MatrixViewMut<'a, R, U1, T>;
    type COUNT = C;

    #[inline(always)]
    fn count(&self) -> C {
        self.view.ncols()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let column = self.next;
        self.next += 1;
        // SAFETY: as for the rows.
        unsafe { self.view.block(0, column, self.view.nrows(), U1) }
    }
}

/// The rows of a [`RowMajor`](crate::RowMajor), in order, each a `&View` of
/// its `C` elements: what [`RowMajorView::rows`](crate::RowMajorView::rows)
/// returns.
pub struct RowViews<'a, R, C, T> {
    cells: &'a [T],
    nrows: R,
    ncols: C,
    next: usize,
}

impl<'a, R: Nat, C: Nat, T> RowViews<'a, R, C, T> {
    /// # Safety
    ///
    /// `cells` are `nrows` rows of `ncols` elements, row by row.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn new(cells: &'a [T], nrows: R, ncols: C) -> Self {
        debug_assert_eq!(cells.len(), nrows.value() * ncols.value());
        RowViews {
            cells,
            nrows,
            ncols,
            next: 0,
        }
    }
}

// SAFETY: the count is the number of rows, and the `k`th call returns row
// `k`, which is in range for the first `R` calls.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat + 'a, T> FixedIterator for RowViews<'a, R, C, T> {
    type Item = &'a View<C, T>;
    type COUNT = R;

    #[inline(always)]
    fn count(&self) -> R {
        self.nrows
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> &'a View<C, T> {
        let row = self.next;
        self.next += 1;
        // SAFETY: the caller takes at most `R` items, so `row` is below the
        // number of rows, and its `C` elements start at `row * C`, borrowed
        // for `'a`.
        unsafe {
            let first = self.cells.as_ptr().add(row * self.ncols.value());
            cells::view(first, self.ncols)
        }
    }
}

/// The rows of a [`RowMajor`](crate::RowMajor), in order, each a `&mut View`
/// of its `C` elements: what
/// [`RowMajorView::rows_mut`](crate::RowMajorView::rows_mut) returns. Each row
/// is a view of its own, so they can all live at once.
pub struct RowViewsMut<'a, R, C, T> {
    // A pointer, not `&mut [T]`: each row is made from it, and a fresh
    // `&mut [T]` for each would overlap the rows made before.
    first: *mut T,
    nrows: R,
    ncols: C,
    next: usize,
    borrow: PhantomData<&'a mut [T]>,
}

impl<'a, R: Nat, C: Nat, T> RowViewsMut<'a, R, C, T> {
    /// # Safety
    ///
    /// For `'a`, `first` points to `nrows` rows of `ncols` elements, row by
    /// row, which nothing else reaches.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn new(first: *mut T, nrows: R, ncols: C) -> Self {
        RowViewsMut {
            first,
            nrows,
            ncols,
            next: 0,
            borrow: PhantomData,
        }
    }
}

// SAFETY: as for `RowViews`.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat + 'a, T> FixedIterator for RowViewsMut<'a, R, C, T> {
    type Item = &'a mut View<C, T>;
    type COUNT = R;

    #[inline(always)]
    fn count(&self) -> R {
        self.nrows
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> &'a mut View<C, T> {
        let row = self.next;
        self.next += 1;
        // SAFETY: `row` is in range, as for `RowViews`. The elements are
        // borrowed mutably for `'a`, and each row is taken once, so the rows
        // are disjoint.
        unsafe {
            let first = self.first.add(row * self.ncols.value());
            cells::view_mut(first, self.ncols)
        }
    }
}

impl<'a, R: Nat, C: Nat, T, A> IntoIterator for Lanes<'a, R, C, T, A>
where
    Self: FixedIterator,
{
    type Item = <Self as FixedIterator>::Item;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Counted<Self> {
        Counted::new(self)
    }
}

impl<'a, R: Nat, C: Nat, T, A> IntoIterator for LanesMut<'a, R, C, T, A>
where
    Self: FixedIterator,
{
    type Item = <Self as FixedIterator>::Item;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Counted<Self> {
        Counted::new(self)
    }
}

impl<'a, R: Nat, C: Nat, T> IntoIterator for RowViews<'a, R, C, T>
where
    Self: FixedIterator,
{
    type Item = <Self as FixedIterator>::Item;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Counted<Self> {
        Counted::new(self)
    }
}

impl<'a, R: Nat, C: Nat, T> IntoIterator for RowViewsMut<'a, R, C, T>
where
    Self: FixedIterator,
{
    type Item = <Self as FixedIterator>::Item;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Counted<Self> {
        Counted::new(self)
    }
}
