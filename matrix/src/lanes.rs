//! [`Lanes`] and [`LanesMut`]: the rows or the columns of a matrix, as views.

use crate::axis::{Cols, Rows};
use crate::{Matrix, MatrixMut};
use core::marker::PhantomData;
use entype::algebra::U1;
use entype::iter::{Counted, FixedIterator};

/// The views of the rows of a matrix, for `A` = [`Rows`], or of its columns,
/// for `A` = [`Cols`], in order: what [`rows`](crate::MatrixExt::rows) and
/// [`cols`](crate::MatrixExt::cols) return.
pub struct Lanes<'a, X, A> {
    matrix: &'a X,
    next: usize,
    axis: PhantomData<A>,
}

impl<'a, X, A> Lanes<'a, X, A> {
    #[inline(always)]
    pub(crate) fn new(matrix: &'a X) -> Self {
        Lanes {
            matrix,
            next: 0,
            axis: PhantomData,
        }
    }
}

// SAFETY: the count is the number of rows, and the `k`th call returns row
// `k`, which is in range for the first `Rows` calls.
#[allow(unsafe_code)]
unsafe impl<'a, X: Matrix> FixedIterator for Lanes<'a, X, Rows> {
    type Item = X::View<'a, U1, X::Cols>;
    type COUNT = X::Rows;

    #[inline(always)]
    fn count(&self) -> X::Rows {
        self.matrix.nrows()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let row = self.next;
        self.next += 1;
        // SAFETY: the caller takes at most `Rows` items, so `row` is below
        // the number of rows.
        unsafe { self.matrix.view_unchecked(row, 0, U1, self.matrix.ncols()) }
    }
}

// SAFETY: as for the rows.
#[allow(unsafe_code)]
unsafe impl<'a, X: Matrix> FixedIterator for Lanes<'a, X, Cols> {
    type Item = X::View<'a, X::Rows, U1>;
    type COUNT = X::Cols;

    #[inline(always)]
    fn count(&self) -> X::Cols {
        self.matrix.ncols()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let column = self.next;
        self.next += 1;
        // SAFETY: as for the rows.
        unsafe {
            self.matrix
                .view_unchecked(0, column, self.matrix.nrows(), U1)
        }
    }
}

/// The mutable views of the rows or the columns of a matrix, in order: what
/// [`rows_mut`](crate::MatrixExt::rows_mut) and
/// [`cols_mut`](crate::MatrixExt::cols_mut) return. See [`Lanes`].
pub struct LanesMut<'a, X: Matrix, A> {
    // A pointer, not `&mut X`: each view is made from it, and a fresh
    // `&mut X` for each would overlap the views made before.
    matrix: *mut X,
    // Read once here, so that the matrix is not read again while views of it
    // live.
    nrows: X::Rows,
    ncols: X::Cols,
    next: usize,
    borrow: PhantomData<(&'a mut X, A)>,
}

impl<'a, X: Matrix, A> LanesMut<'a, X, A> {
    #[inline(always)]
    pub(crate) fn new(matrix: &'a mut X) -> Self {
        LanesMut {
            nrows: matrix.nrows(),
            ncols: matrix.ncols(),
            matrix,
            next: 0,
            borrow: PhantomData,
        }
    }
}

// SAFETY: as for `Lanes`.
#[allow(unsafe_code)]
unsafe impl<'a, X: MatrixMut> FixedIterator for LanesMut<'a, X, Rows> {
    type Item = X::ViewMut<'a, U1, X::Cols>;
    type COUNT = X::Rows;

    #[inline(always)]
    fn count(&self) -> X::Rows {
        self.nrows
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let row = self.next;
        self.next += 1;
        // SAFETY: `row` is in range, as for `Lanes`. The matrix is borrowed
        // mutably for `'a`, and each row is taken once, so the views are of
        // disjoint blocks.
        unsafe { X::view_mut_unchecked(self.matrix, row, 0, U1, self.ncols) }
    }
}

// SAFETY: as for the rows.
#[allow(unsafe_code)]
unsafe impl<'a, X: MatrixMut> FixedIterator for LanesMut<'a, X, Cols> {
    type Item = X::ViewMut<'a, X::Rows, U1>;
    type COUNT = X::Cols;

    #[inline(always)]
    fn count(&self) -> X::Cols {
        self.ncols
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let column = self.next;
        self.next += 1;
        // SAFETY: as for the rows.
        unsafe { X::view_mut_unchecked(self.matrix, 0, column, self.nrows, U1) }
    }
}

impl<'a, X, A> IntoIterator for Lanes<'a, X, A>
where
    Self: FixedIterator,
{
    type Item = <Self as FixedIterator>::Item;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Counted<Self> {
        Counted::new(self)
    }
}

impl<'a, X: Matrix, A> IntoIterator for LanesMut<'a, X, A>
where
    Self: FixedIterator,
{
    type Item = <Self as FixedIterator>::Item;
    type IntoIter = Counted<Self>;

    fn into_iter(self) -> Counted<Self> {
        Counted::new(self)
    }
}
