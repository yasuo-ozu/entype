//! [`MatrixView`] and [`MatrixViewMut`]: elements of a matrix in place, as a
//! pointer and the steps between rows and between columns.

use crate::{Lanes, LanesMut, Matrix, MatrixExt, MatrixMut, axis};
use core::marker::PhantomData;
use core::ops::{Index, IndexMut};
use entype::algebra::{NatMul, Prod, U0, U1};
use entype::iter::{Counted, FixedIterator, IntoFixedIterator};
use entype::nat::Nat;
use entype::proof::{Side, Within};

/// `R` rows and `C` columns of elements of a matrix, in place. It is a
/// [`Matrix`] too, and costs a pointer and two steps: the counts take no room
/// when they are static.
pub struct MatrixView<'a, R: Nat, C: Nat, T> {
    first: *const T,
    nrows: R,
    ncols: C,
    // How far apart, in elements, two rows are, and two columns.
    row_step: usize,
    col_step: usize,
    elements: PhantomData<&'a T>,
}

/// `R` rows and `C` columns of elements of a matrix, in place, that it
/// changes. See [`MatrixView`].
pub struct MatrixViewMut<'a, R: Nat, C: Nat, T> {
    first: *mut T,
    nrows: R,
    ncols: C,
    row_step: usize,
    col_step: usize,
    elements: PhantomData<&'a mut T>,
}

/// The offset of the element at `(row, column)`, for the first element of a
/// block. It wraps rather than panics: for an empty block, the position may be
/// past the end, and nothing is read there.
#[inline(always)]
fn offset(row: usize, column: usize, row_step: usize, col_step: usize) -> usize {
    row.wrapping_mul(row_step)
        .wrapping_add(column.wrapping_mul(col_step))
}

impl<'a, R: Nat, C: Nat, T> MatrixView<'a, R, C, T> {
    /// # Safety
    ///
    /// For `'a`, the element at `(row, column)` is at
    /// `first + row * row_step + column * col_step` for every `row` below
    /// `nrows` and `column` below `ncols`, and nothing changes the elements
    /// except inside an `UnsafeCell`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn from_raw_parts(
        first: *const T,
        nrows: R,
        ncols: C,
        row_step: usize,
        col_step: usize,
    ) -> Self {
        MatrixView {
            first,
            nrows,
            ncols,
            row_step,
            col_step,
            elements: PhantomData,
        }
    }

    /// Returns the transpose, as a view of the same elements: it only swaps
    /// the steps.
    #[inline(always)]
    pub fn t(self) -> MatrixView<'a, C, R, T> {
        MatrixView {
            first: self.first,
            nrows: self.ncols,
            ncols: self.nrows,
            row_step: self.col_step,
            col_step: self.row_step,
            elements: PhantomData,
        }
    }

    #[inline(always)]
    fn block_start(&self, row: usize, column: usize) -> *const T {
        self.first
            .wrapping_add(offset(row, column, self.row_step, self.col_step))
    }

    /// The view of `nrows` rows and `ncols` columns whose first element is at
    /// `(row, column)`.
    ///
    /// # Safety
    ///
    /// `row + nrows` is at most the number of rows, and `column + ncols` at
    /// most the number of columns.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn block<M: Nat, N: Nat>(
        self,
        row: usize,
        column: usize,
        nrows: M,
        ncols: N,
    ) -> MatrixView<'a, M, N, T> {
        // SAFETY: the block is in range, so its elements are elements of
        // this view, borrowed for `'a`.
        unsafe {
            MatrixView::from_raw_parts(
                self.block_start(row, column),
                nrows,
                ncols,
                self.row_step,
                self.col_step,
            )
        }
    }

    /// Returns a view of one row. `row` is evidence that it is below the
    /// number of rows, as for [`at`](MatrixExt::at).
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn row<P: Within<U0, R>>(&self, row: P) -> MatrixView<'a, U1, C, T> {
        // SAFETY: `row` is below the number of rows, as for `at`.
        unsafe { self.block(row.n().to_usize(), 0, U1, self.ncols) }
    }

    /// Returns a view of one column. See [`row`](Self::row).
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn col<Q: Within<U0, C>>(&self, column: Q) -> MatrixView<'a, R, U1, T> {
        // SAFETY: `column` is below the number of columns, as for `at`.
        unsafe { self.block(0, column.n().to_usize(), self.nrows, U1) }
    }

    /// Returns the views of the rows, in order, as a fixed iterator of count
    /// `R`.
    #[inline(always)]
    pub fn rows(&self) -> Lanes<'a, R, C, T, axis::Rows> {
        Lanes::new(*self)
    }

    /// Returns the views of the columns, in order, as a fixed iterator of
    /// count `C`.
    #[inline(always)]
    pub fn cols(&self) -> Lanes<'a, R, C, T, axis::Cols> {
        Lanes::new(*self)
    }
}

impl<'a, R: Nat, C: Nat, T> MatrixViewMut<'a, R, C, T> {
    /// # Safety
    ///
    /// As for [`MatrixView::from_raw_parts`], and for `'a`, nothing else reads
    /// or writes the elements.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn from_raw_parts(
        first: *mut T,
        nrows: R,
        ncols: C,
        row_step: usize,
        col_step: usize,
    ) -> Self {
        MatrixViewMut {
            first,
            nrows,
            ncols,
            row_step,
            col_step,
            elements: PhantomData,
        }
    }

    /// Returns the transpose, as a view of the same elements: it only swaps
    /// the steps.
    #[inline(always)]
    pub fn t(self) -> MatrixViewMut<'a, C, R, T> {
        MatrixViewMut {
            first: self.first,
            nrows: self.ncols,
            ncols: self.nrows,
            row_step: self.col_step,
            col_step: self.row_step,
            elements: PhantomData,
        }
    }

    #[inline(always)]
    fn block_start(&self, row: usize, column: usize) -> *mut T {
        self.first
            .wrapping_add(offset(row, column, self.row_step, self.col_step))
    }

    /// The mutable view of `nrows` rows and `ncols` columns whose first
    /// element is at `(row, column)`. It reads the fields only, so the views
    /// made before stay valid.
    ///
    /// # Safety
    ///
    /// The block is in range, as for [`MatrixView::block`]. For `'b`, the
    /// views made from this one are of disjoint blocks, and nothing else
    /// reaches their elements.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn block<'b, M: Nat, N: Nat>(
        &self,
        row: usize,
        column: usize,
        nrows: M,
        ncols: N,
    ) -> MatrixViewMut<'b, M, N, T> {
        // SAFETY: the block is in range, and the caller keeps the views of
        // it apart from the others.
        unsafe {
            MatrixViewMut::from_raw_parts(
                self.block_start(row, column),
                nrows,
                ncols,
                self.row_step,
                self.col_step,
            )
        }
    }

    /// The same elements, as a view that reads them, for as long as this one
    /// is borrowed.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn as_view(&self) -> MatrixView<'_, R, C, T> {
        // SAFETY: the elements are borrowed from `self`, so nothing changes
        // them while the view lives.
        unsafe {
            MatrixView::from_raw_parts(
                self.first,
                self.nrows,
                self.ncols,
                self.row_step,
                self.col_step,
            )
        }
    }

    /// Returns a view of one row. See [`MatrixView::row`].
    #[inline(always)]
    pub fn row<P: Within<U0, R>>(&self, row: P) -> MatrixView<'_, U1, C, T> {
        self.as_view().row(row)
    }

    /// Returns a view of one column. See [`MatrixView::row`].
    #[inline(always)]
    pub fn col<Q: Within<U0, C>>(&self, column: Q) -> MatrixView<'_, R, U1, T> {
        self.as_view().col(column)
    }

    /// Returns a mutable view of one row. See [`MatrixView::row`].
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn row_mut<P: Within<U0, R>>(&mut self, row: P) -> MatrixViewMut<'_, U1, C, T> {
        // SAFETY: `row` is below the number of rows, as for `at`, and the
        // view is borrowed mutably for as long as the one row lives.
        unsafe { self.block(row.n().to_usize(), 0, U1, self.ncols) }
    }

    /// Returns a mutable view of one column. See [`MatrixView::row`].
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn col_mut<Q: Within<U0, C>>(&mut self, column: Q) -> MatrixViewMut<'_, R, U1, T> {
        // SAFETY: as for `row_mut`.
        unsafe { self.block(0, column.n().to_usize(), self.nrows, U1) }
    }

    /// Returns the views of the rows, in order. See [`MatrixView::rows`].
    #[inline(always)]
    pub fn rows(&self) -> Lanes<'_, R, C, T, axis::Rows> {
        self.as_view().rows()
    }

    /// Returns the views of the columns, in order. See [`MatrixView::cols`].
    #[inline(always)]
    pub fn cols(&self) -> Lanes<'_, R, C, T, axis::Cols> {
        self.as_view().cols()
    }

    /// Returns the mutable views of the rows, in order. Each row is a view of
    /// its own, so they can all live at once.
    #[inline(always)]
    pub fn rows_mut(&mut self) -> LanesMut<'_, R, C, T, axis::Rows> {
        LanesMut::new(self.reborrow())
    }

    /// Returns the mutable views of the columns, in order. See
    /// [`rows_mut`](Self::rows_mut).
    #[inline(always)]
    pub fn cols_mut(&mut self) -> LanesMut<'_, R, C, T, axis::Cols> {
        LanesMut::new(self.reborrow())
    }

    /// The same elements, for as long as this view is borrowed mutably.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn reborrow(&mut self) -> MatrixViewMut<'_, R, C, T> {
        // SAFETY: the whole view is in range, and it is borrowed mutably for
        // as long as the one new view lives.
        unsafe { self.block(0, 0, self.nrows, self.ncols) }
    }
}

impl<R: Nat, C: Nat, T> Clone for MatrixView<'_, R, C, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<R: Nat, C: Nat, T> Copy for MatrixView<'_, R, C, T> {}

// SAFETY: a `MatrixView` is a shared borrow of its elements, as `&[T]` is.
#[allow(unsafe_code)]
unsafe impl<R: Nat + Send, C: Nat + Send, T: Sync> Send for MatrixView<'_, R, C, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<R: Nat + Sync, C: Nat + Sync, T: Sync> Sync for MatrixView<'_, R, C, T> {}
// SAFETY: a `MatrixViewMut` is a mutable borrow of its elements, as
// `&mut [T]` is.
#[allow(unsafe_code)]
unsafe impl<R: Nat + Send, C: Nat + Send, T: Send> Send for MatrixViewMut<'_, R, C, T> {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl<R: Nat + Sync, C: Nat + Sync, T: Sync> Sync for MatrixViewMut<'_, R, C, T> {}

// SAFETY: `from_raw_parts` puts every element in range where `first` and the
// steps find it.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> Matrix for MatrixView<'a, R, C, T> {
    type Rows = R;
    type Cols = C;
    type Elem = T;
    type View = Self;

    #[inline(always)]
    fn nrows(&self) -> R {
        self.nrows
    }

    #[inline(always)]
    fn ncols(&self) -> C {
        self.ncols
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn at_unchecked(&self, row: usize, column: usize) -> &T {
        debug_assert!(row < self.nrows.value() && column < self.ncols.value());
        // SAFETY: the caller keeps the position in range, where the element
        // is, as `from_raw_parts` says.
        unsafe { &*self.first.add(row * self.row_step + column * self.col_step) }
    }

    #[inline(always)]
    fn view(&self) -> &Self {
        self
    }
}

// SAFETY: as for `MatrixView`.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> Matrix for MatrixViewMut<'a, R, C, T> {
    type Rows = R;
    type Cols = C;
    type Elem = T;
    type View = Self;

    #[inline(always)]
    fn nrows(&self) -> R {
        self.nrows
    }

    #[inline(always)]
    fn ncols(&self) -> C {
        self.ncols
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn at_unchecked(&self, row: usize, column: usize) -> &T {
        debug_assert!(row < self.nrows.value() && column < self.ncols.value());
        // SAFETY: as for `MatrixView`.
        unsafe { &*self.first.add(row * self.row_step + column * self.col_step) }
    }

    #[inline(always)]
    fn view(&self) -> &Self {
        self
    }
}

// SAFETY: as for `Matrix`.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> MatrixMut for MatrixViewMut<'a, R, C, T> {
    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn at_unchecked_mut(&mut self, row: usize, column: usize) -> &mut T {
        debug_assert!(row < self.nrows.value() && column < self.ncols.value());
        // SAFETY: as for `at_unchecked`, and the view is borrowed mutably.
        unsafe { &mut *self.first.add(row * self.row_step + column * self.col_step) }
    }

    #[inline(always)]
    fn view_mut(&mut self) -> &mut Self {
        self
    }
}

/// Indexes the view by `(row, column)`, as [`at`](MatrixExt::at) does.
impl<R: Nat, C: Nat, T, P, Q> Index<(P, Q)> for MatrixView<'_, R, C, T>
where
    P: Within<U0, R>,
    Q: Within<U0, C>,
{
    type Output = T;

    #[inline(always)]
    fn index(&self, (row, column): (P, Q)) -> &T {
        self.at(row, column)
    }
}

/// Indexes the view by `(row, column)`, as [`at`](MatrixExt::at) does.
impl<R: Nat, C: Nat, T, P, Q> Index<(P, Q)> for MatrixViewMut<'_, R, C, T>
where
    P: Within<U0, R>,
    Q: Within<U0, C>,
{
    type Output = T;

    #[inline(always)]
    fn index(&self, (row, column): (P, Q)) -> &T {
        self.at(row, column)
    }
}

impl<R: Nat, C: Nat, T, P, Q> IndexMut<(P, Q)> for MatrixViewMut<'_, R, C, T>
where
    P: Within<U0, R>,
    Q: Within<U0, C>,
{
    #[inline(always)]
    fn index_mut(&mut self, (row, column): (P, Q)) -> &mut T {
        self.at_mut(row, column)
    }
}

/// The elements of a [`MatrixView`], by reference, row by row.
pub struct Iter<'a, R: Nat, C: Nat, T> {
    view: MatrixView<'a, R, C, T>,
    row: usize,
    column: usize,
}

// SAFETY: the count is `R * C`, and each call takes the next position, row
// by row, so the first `R * C` calls stay in range.
#[allow(unsafe_code)]
unsafe impl<'a, R: NatMul<C>, C: Nat, T> FixedIterator for Iter<'a, R, C, T> {
    type Item = &'a T;
    type COUNT = Prod<R, C>;

    #[inline(always)]
    fn count(&self) -> Prod<R, C> {
        self.view.nrows * self.view.ncols
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> &'a T {
        // SAFETY: the caller takes at most `R * C` items, so the position is
        // in range, and the elements are borrowed for `'a`.
        let v = &self.view;
        let item = unsafe {
            &*v.first
                .add(self.row * v.row_step + self.column * v.col_step)
        };
        self.column += 1;
        if self.column == self.view.ncols.value() {
            self.column = 0;
            self.row += 1;
        }
        item
    }
}

/// Iterates over the elements by reference, row by row.
impl<'a, R: NatMul<C>, C: Nat, T> IntoFixedIterator for MatrixView<'a, R, C, T> {
    type Item = &'a T;
    type COUNT = Prod<R, C>;
    type IntoFixedIter = Iter<'a, R, C, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Iter<'a, R, C, T> {
        Iter {
            view: self,
            row: 0,
            column: 0,
        }
    }
}

impl<'a, R: NatMul<C>, C: Nat, T> IntoIterator for MatrixView<'a, R, C, T> {
    type Item = &'a T;
    type IntoIter = Counted<Iter<'a, R, C, T>>;

    fn into_iter(self) -> Self::IntoIter {
        Counted::new(self.into_fixed_iter())
    }
}

impl<R: Nat, C: Nat, T> core::fmt::Debug for MatrixView<'_, R, C, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "MatrixView({}x{})",
            self.nrows.value(),
            self.ncols.value()
        )
    }
}

impl<R: Nat, C: Nat, T> core::fmt::Debug for MatrixViewMut<'_, R, C, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "MatrixViewMut({}x{})",
            self.nrows.value(),
            self.ncols.value()
        )
    }
}
