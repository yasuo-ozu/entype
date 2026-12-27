// The crate docs are the README, so the two cannot drift apart, and its
// example is compiled and run as a doctest.
#![doc = include_str!("../README.md")]
#![no_std]
// `deny`, not `forbid`, so that a few items can allow it: the `unsafe trait`s
// `Matrix` and `MatrixMut`, their impls and the code that calls their
// unchecked methods, the views, which hold raw pointers, the code that relies
// on the layout `entype` documents for an `Array` or a `View` (in `cells`, and
// `RowMajor::new`), and the code that calls `next_unchecked` or skips a check
// the types make needless.
#![deny(unsafe_code)]
#![warn(missing_docs)]

extern crate alloc;

pub mod axis;
mod cells;
mod lanes;
mod rewrite;
mod row_major;
mod view;

pub use lanes::{Lanes, LanesMut, RowViews, RowViewsMut};
pub use rewrite::RewriteMatrix;
pub use row_major::{RowMajor, RowMajorView};
pub use view::{Iter, MatrixView, MatrixViewMut};

use core::ops::{Add, Mul};
use entype::algebra::{NatMul, Prod, U0};
use entype::nat::Nat;
use entype::proof::{Side, Within};

/// A matrix whose numbers of rows and columns are numbers in its type.
///
/// An element is reached by evidence that its row and column are in range, as
/// an element of an `Array` is: a number whose type is smaller, or a proof
/// `InRange`. So [`at`](MatrixExt::at) does no check at run time.
///
/// [`dot`](MatrixExt::dot) and [`kron`](MatrixExt::kron) take any two
/// matrices, and return a [`RowMajor`].
///
/// The trait is dyn-compatible: `at`, `dot` and `kron` are in [`MatrixExt`],
/// which every `Matrix` has, `dyn Matrix<Rows = R, Cols = C, Elem = T>` too.
/// Views need a sized matrix.
///
/// # Safety
///
/// An impl promises that [`at_unchecked`](Self::at_unchecked) returns a
/// reference to an element for every `row` below the value of
/// [`nrows`](Self::nrows) and every `column` below the value of
/// [`ncols`](Self::ncols).
#[allow(unsafe_code)]
pub unsafe trait Matrix {
    /// The type of the number of rows.
    type Rows: Nat;
    /// The type of the number of columns.
    type Cols: Nat;
    /// The type of the elements.
    type Elem;
    /// The whole matrix, in place: what [`view`](Self::view) borrows, and
    /// [`view_mut`](MatrixMut::view_mut) borrows mutably.
    type View: ?Sized + Matrix<Rows = Self::Rows, Cols = Self::Cols, Elem = Self::Elem>
    where
        Self: Sized;

    /// Returns the number of rows.
    fn nrows(&self) -> Self::Rows;

    /// Returns the number of columns.
    fn ncols(&self) -> Self::Cols;

    /// Returns the element at `(row, column)`, with no check.
    ///
    /// # Safety
    ///
    /// `row` is below the number of rows, and `column` below the number of
    /// columns.
    #[allow(unsafe_code)]
    unsafe fn at_unchecked(&self, row: usize, column: usize) -> &Self::Elem;

    /// Returns a view of the whole matrix.
    fn view(&self) -> &Self::View
    where
        Self: Sized;
}

/// A [`Matrix`] whose elements can be changed in place.
///
/// # Safety
///
/// An impl promises that [`at_unchecked_mut`](Self::at_unchecked_mut) returns
/// a reference to an element for every `row` and `column` in range, as
/// `at_unchecked` does.
#[allow(unsafe_code)]
pub unsafe trait MatrixMut: Matrix {
    /// Returns the element at `(row, column)` mutably, with no check.
    ///
    /// # Safety
    ///
    /// As for [`at_unchecked`](Matrix::at_unchecked).
    #[allow(unsafe_code)]
    unsafe fn at_unchecked_mut(&mut self, row: usize, column: usize) -> &mut Self::Elem;

    /// Returns a mutable view of the whole matrix.
    fn view_mut(&mut self) -> &mut Self::View
    where
        Self: Sized;
}

/// The methods of a [`Matrix`] that are generic, and so cannot be in a
/// `dyn Matrix`. Every `Matrix` has them, `dyn Matrix` too.
///
/// ```
/// use entype::algebra::{U0, U1, U2};
/// use entype_matrix::{Matrix, MatrixExt, RowMajor};
///
/// let a: RowMajor<U2, U2, i32> = RowMajor::new([[1, 2], [3, 4]]);
/// let d: &dyn Matrix<Rows = U2, Cols = U2, Elem = i32> = &a;
/// assert_eq!(*d.dot(d).at(U1, U0), 15);
/// ```
pub trait MatrixExt: Matrix {
    /// Returns the element at `(row, column)`. Each index is evidence that it
    /// is below its count, as for indexing an `Array`: a number whose type is
    /// smaller, or a proof `InRange`. There is no bounds check.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn at<P, Q>(&self, row: P, column: Q) -> &Self::Elem
    where
        P: Within<U0, Self::Rows>,
        Q: Within<U0, Self::Cols>,
    {
        let (row, column) = (row.n().to_usize(), column.n().to_usize());
        // SAFETY: `Within` is sealed, so as for indexing an `Array`, `row` is
        // below the value of `Rows`, which is the number of rows, since every
        // number of one type holds one value. Likewise for `column`.
        unsafe { self.at_unchecked(row, column) }
    }

    /// Returns the element at `(row, column)` mutably. See [`at`](Self::at).
    #[allow(unsafe_code)]
    #[inline(always)]
    fn at_mut<P, Q>(&mut self, row: P, column: Q) -> &mut Self::Elem
    where
        Self: MatrixMut,
        P: Within<U0, Self::Rows>,
        Q: Within<U0, Self::Cols>,
    {
        let (row, column) = (row.n().to_usize(), column.n().to_usize());
        // SAFETY: as for `at`.
        unsafe { self.at_unchecked_mut(row, column) }
    }

    /// Returns the matrix product: for `self` of `R` rows and `C` columns,
    /// `(R × C) · (C × C2)` is `R × C2`.
    ///
    /// The rows of `other` have the type `C` of the columns of `self`, so they
    /// are one number: the product cannot fail, and nothing is checked at run
    /// time. Where the types do not show that, check it on purpose first, as
    /// with `entype::scope::if_equal`.
    ///
    /// ```
    /// use entype::algebra::{U0, U2, U3};
    /// use entype_matrix::{MatrixExt, RowMajor};
    ///
    /// let a = RowMajor::from_fn_with(U2::default(), U3::default(), |r, c| (r * 3 + c) as i32);
    /// let b = RowMajor::from_fn_with(U3::default(), U2::default(), |r, c| (r * 2 + c) as i32);
    /// assert_eq!(*a.dot(&b).at(U0, U0), 10);
    /// ```
    #[allow(unsafe_code)]
    fn dot<M>(&self, other: &M) -> RowMajor<Self::Rows, M::Cols, Self::Elem>
    where
        M: Matrix<Rows = Self::Cols, Elem = Self::Elem> + ?Sized,
        Self::Rows: NatMul<M::Cols>,
        Self::Elem: Add<Output = Self::Elem> + Mul<Output = Self::Elem> + Default + Clone,
    {
        let inner = self.ncols().value();
        RowMajor::from_fn_with(self.nrows(), other.ncols(), |row, column| {
            (0..inner).fold(Self::Elem::default(), |acc, k| {
                // SAFETY: `row` and `column` are below the rows of `self`
                // and the columns of `other`, as `from_fn_with` gives
                // them. `k` is below `inner`: the columns of `self`, and
                // the rows of `other`, which have the same type, so the
                // same value.
                let (a, b) = unsafe { (self.at_unchecked(row, k), other.at_unchecked(k, column)) };
                acc + a.clone() * b.clone()
            })
        })
    }

    /// Returns the Kronecker product: for `self` of `R` rows and `C` columns,
    /// `(R × C) ⊗ (R2 × C2)` is `(R · R2) × (C · C2)`.
    ///
    /// The types work out the new dimensions. So with labeled numbers, the new
    /// dimensions are labeled numbers made from the same labels.
    #[allow(clippy::type_complexity, unsafe_code)]
    fn kron<M>(
        &self,
        other: &M,
    ) -> RowMajor<Prod<Self::Rows, M::Rows>, Prod<Self::Cols, M::Cols>, Self::Elem>
    where
        M: Matrix<Elem = Self::Elem> + ?Sized,
        Self::Rows: NatMul<M::Rows>,
        Self::Cols: NatMul<M::Cols>,
        Prod<Self::Rows, M::Rows>: NatMul<Prod<Self::Cols, M::Cols>>,
        Self::Elem: Mul<Output = Self::Elem> + Clone,
    {
        let (r2, c2) = (other.nrows().value(), other.ncols().value());
        RowMajor::from_fn_with(
            self.nrows() * other.nrows(),
            self.ncols() * other.ncols(),
            |row, column| {
                // SAFETY: with no rows or no columns in `other` there are no
                // cells, so this never runs: the divisions need no check.
                unsafe { core::hint::assert_unchecked(r2 != 0 && c2 != 0) };
                // SAFETY: `row` is below `R * R2`, so `row / r2` is below `R`
                // and `row % r2` below `R2`, and likewise for the columns.
                let (a, b) = unsafe {
                    (
                        self.at_unchecked(row / r2, column / c2),
                        other.at_unchecked(row % r2, column % c2),
                    )
                };
                a.clone() * b.clone()
            },
        )
    }
}

impl<M: Matrix + ?Sized> MatrixExt for M {}
