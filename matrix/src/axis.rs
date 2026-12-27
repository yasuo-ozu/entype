//! The two axes of a matrix, [`Rows`] and [`Cols`], which pick what
//! [`RowMajor::concatenate`] and [`RowMajor::stack`] join, and what
//! [`Lanes`](crate::Lanes) yields.

use crate::RowMajor;
use crate::row_major::join;
use core::ops::Mul;
use entype::algebra::{NatAdd, NatMul, Prod};
use entype::iter::{FixedIterator, IntoFixedIterator};
use entype::nat::Nat;

/// Along the rows: one matrix below the other, or a matrix built row by row.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Rows;

/// Along the columns: one matrix to the right of the other, or a matrix built
/// column by column.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Cols;

/// Joins two matrices along the axis `A`. See [`RowMajor::concatenate`].
pub trait Concatenate<A, M> {
    /// The joined matrix.
    type Output;

    /// Joins `other` to `self` along `axis`.
    fn concatenate(self, axis: A, other: M) -> Self::Output;
}

/// Builds a matrix from its lanes along the axis `A`. See
/// [`RowMajor::stack`].
pub trait Stack<A, L, I>: Sized {
    /// Builds the matrix from `lanes`, each of `len` items.
    fn stack(axis: A, len: L, lanes: I) -> Self;
}

impl<R, R2, S, C, T> Concatenate<Rows, RowMajor<R2, C, T>> for RowMajor<R, C, T>
where
    R: NatMul<C> + NatAdd<R2, Output = S>,
    R2: NatMul<C>,
    S: NatMul<C>,
    C: Nat,
{
    type Output = RowMajor<S, C, T>;

    #[allow(unsafe_code)]
    fn concatenate(self, _: Rows, other: RowMajor<R2, C, T>) -> RowMajor<S, C, T> {
        let top = self.rows.value();
        let (a, b) = (self.cells.into_fixed_iter(), other.cells.into_fixed_iter());
        // SAFETY: row by row, the first `R` rows take `R * C` cells, the count
        // of `a`, and the other `R2` rows `R2 * C`, the count of `b`.
        unsafe { join(self.rows + other.rows, self.cols, a, b, |row, _| row < top) }
    }
}

impl<R, C, C2, S, T> Concatenate<Cols, RowMajor<R, C2, T>> for RowMajor<R, C, T>
where
    R: NatMul<C> + NatMul<C2> + NatMul<S>,
    C: NatAdd<C2, Output = S>,
    C2: Nat,
    S: Nat,
{
    type Output = RowMajor<R, S, T>;

    #[allow(unsafe_code)]
    fn concatenate(self, _: Cols, other: RowMajor<R, C2, T>) -> RowMajor<R, S, T> {
        let left = self.cols.value();
        let (a, b) = (self.cells.into_fixed_iter(), other.cells.into_fixed_iter());
        // SAFETY: in each of the `R` rows, the first `C` columns take cells of
        // `a`, and the other `C2` cells of `b`: `R * C` and `R * C2`, their
        // counts.
        unsafe {
            join(self.rows, self.cols + other.cols, a, b, |_, column| {
                column < left
            })
        }
    }
}

impl<R, C, T, I> Stack<Rows, C, I> for RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    I: IntoFixedIterator<COUNT = R>,
    I::Item: IntoFixedIterator<Item = T, COUNT = C>,
{
    #[allow(unsafe_code)]
    fn stack(_: Rows, cols: C, rows: I) -> Self {
        let mut rows = rows.into_fixed_iter();
        let mut row = None;
        RowMajor::from_fn_with(rows.count(), cols, |_, column| {
            // SAFETY: `from_fn_with` goes row by row, so each of the `R` rows
            // starts at column 0, which takes the next of the `R` items of
            // `rows`. Each gives the `C` cells of its row, its count.
            unsafe {
                if column == 0 {
                    row = Some(rows.next_unchecked().into_fixed_iter());
                }
                row.as_mut().unwrap_unchecked().next_unchecked()
            }
        })
    }
}

impl<R, C, T, I> Stack<Cols, R, I> for RowMajor<R, C, T>
where
    R: NatMul<C> + Mul<C, Output = Prod<C, R>>,
    C: NatMul<R>,
    I: IntoFixedIterator<COUNT = C>,
    I::Item: IntoFixedIterator<Item = T, COUNT = R>,
{
    fn stack(_: Cols, rows: R, cols: I) -> Self {
        // The columns are the rows of the transpose.
        RowMajor::<C, R, T>::stack(Rows, rows, cols).t()
    }
}
