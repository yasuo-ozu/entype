//! [`MatrixView`] and [`MatrixViewMut`]: elements of a matrix in place, as a
//! pointer and the steps between rows and between columns.

use crate::{Matrix, MatrixExt, MatrixMut};
use core::marker::PhantomData;
use core::ops::{Index, IndexMut};
use entype::algebra::{NatMul, Prod, U0};
use entype::iter::{Counted, FixedIterator, IntoFixedIterator};
use entype::nat::Nat;
use entype::proof::Within;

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
pub(crate) fn offset(row: usize, column: usize, row_step: usize, col_step: usize) -> usize {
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

// SAFETY: `from_raw_parts` puts every element in range where `ptr` finds it.
// A block in range of the view is in range of what the view borrows, with the
// same steps.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> Matrix for MatrixView<'a, R, C, T> {
    type Rows = R;
    type Cols = C;
    type Elem = T;
    // The elements are borrowed for `'a`, not only while the view is: so a
    // view made from a view that is a temporary outlives it.
    type View<'b, M: Nat + 'b, N: Nat + 'b>
        = MatrixView<'a, M, N, T>
    where
        Self: 'b;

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

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn view_unchecked<'b, M: Nat + 'b, N: Nat + 'b>(
        &'b self,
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
}

// SAFETY: as for `MatrixView`.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> Matrix for MatrixViewMut<'a, R, C, T> {
    type Rows = R;
    type Cols = C;
    type Elem = T;
    type View<'b, M: Nat + 'b, N: Nat + 'b>
        = MatrixView<'b, M, N, T>
    where
        Self: 'b;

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

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn view_unchecked<'b, M: Nat + 'b, N: Nat + 'b>(
        &'b self,
        row: usize,
        column: usize,
        nrows: M,
        ncols: N,
    ) -> MatrixView<'b, M, N, T> {
        // SAFETY: as for `MatrixView`. The elements are borrowed from `self`
        // for `'b`, so they do not change while the view lives.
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
}

// SAFETY: as for `Matrix`. Distinct positions are distinct elements, so two
// disjoint blocks reach disjoint elements.
#[allow(unsafe_code)]
unsafe impl<'a, R: Nat, C: Nat, T> MatrixMut for MatrixViewMut<'a, R, C, T> {
    type ViewMut<'b, M: Nat + 'b, N: Nat + 'b>
        = MatrixViewMut<'b, M, N, T>
    where
        Self: 'b;

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn at_unchecked_mut(&mut self, row: usize, column: usize) -> &mut T {
        debug_assert!(row < self.nrows.value() && column < self.ncols.value());
        // SAFETY: as for `at_unchecked`, and the view is borrowed mutably.
        unsafe { &mut *self.first.add(row * self.row_step + column * self.col_step) }
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn view_mut_unchecked<'b, M: Nat + 'b, N: Nat + 'b>(
        this: *mut Self,
        row: usize,
        column: usize,
        nrows: M,
        ncols: N,
    ) -> MatrixViewMut<'b, M, N, T>
    where
        Self: 'b,
    {
        // SAFETY: `this` points to a view, and its fields are read, not the
        // elements. The block is in range, and the caller keeps the views of
        // it apart from the others.
        unsafe {
            let this = &*this;
            MatrixViewMut::from_raw_parts(
                this.block_start(row, column),
                nrows,
                ncols,
                this.row_step,
                this.col_step,
            )
        }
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
