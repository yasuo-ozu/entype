//! Matrices whose dimensions are numbers, so the types show the shape of a
//! product.
//!
//! A [`Matrix<R, C, T>`] has `R` rows and `C` columns of `T`. It stores its
//! `R * C` elements row by row.
//!
//! - [`dot`](Matrix::dot) is the matrix product.
//! - [`kron`](Matrix::kron) is the Kronecker product.
//!
//! The [`algebra`](crate::algebra) module works out the shape of each result.
//! A number has only one type, so the same shape written in two ways is the
//! same type.
//!
//! The elements are one [`Array`] of length `R * C`. When `R * C` is a static
//! number, they are stored inline, laid out as `[T; R * C]`. When it is a
//! labeled number, they are in one heap buffer.
//!
//! # Example
//!
//! What [`dot`](Matrix::dot) returns depends on what the types know about the
//! inner dimensions:
//!
//! ```
//! # #[cfg(feature = "alloc")] {
//! use core::convert::Infallible;
//! use entype::algebra::{U2, U3};
//! use entype::array::LengthMismatch;
//! use entype::matrix::Matrix;
//! use entype::nat::Nat;
//!
//! // Static numbers: 2×3 · 3×2 is 2×2, and it cannot fail.
//! let a = Matrix::from_fn_with(U2::default(), U3::default(), |r, c| r * 3 + c);
//! let b = Matrix::from_fn_with(U3::default(), U2::default(), |r, c| r * 2 + c);
//! let p: Result<_, Infallible> = a.dot(&b);
//! assert_eq!(*p.unwrap().at(1, 1), 40);
//!
//! // Labeled numbers: rows×cols · cols×rows is rows×rows, and it cannot fail.
//! # #[cfg(feature = "macros")] {
//! #[entype::entype]
//! fn labeled(r: usize, c: usize) -> (usize, bool) {
//!     let rows = entype!(r);
//!     let cols = entype!(c);
//!     let m = Matrix::from_fn_with(rows, cols, |r, c| r + c);
//!     let t = Matrix::from_fn_with(cols, rows, |r, c| r * c);
//!     let s: Result<_, Infallible> = m.dot(&t);
//!     // Different labels: the inner dimensions are checked at run time.
//!     let bad: Result<_, LengthMismatch> = m.dot(&m);
//!     (s.unwrap().cols().value(), bad.is_err())
//! }
//! assert_eq!(labeled(2, 3), (2, true));
//! # }
//!
//! // `kron` multiplies the dimensions: 2×3 ⊗ 3×2 is 6×6.
//! let k = a.kron(&b);
//! assert_eq!((k.rows().value(), k.cols().value()), (6, 6));
//! # }
//! ```

#![cfg(feature = "alloc")]

use crate::algebra::{NatCmp, NatMul, Prod};
use crate::array::{Array, ZipOutcome};
use crate::nat::Nat;
use core::ops::{Add, Mul};

/// The type that [`dot`](Matrix::dot) returns. Its error type depends on what
/// the types prove about the inner dimensions.
#[cfg(feature = "alloc")]
pub type DotResult<R, C, K, C2, T> =
    Result<Matrix<R, C2, T>, <<C as NatCmp<K>>::Out as ZipOutcome>::Error>;

/// A matrix of `T` with `R` rows and `C` columns.
///
/// It stores its elements row by row, in an [`Array`] of length `R * C`.
pub struct Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    // Kept beside `cells`: the product alone does not say which factor is
    // which, nor, when it is zero, what the other one was.
    rows: R,
    cols: C,
    cells: Array<Prod<R, C>, T>,
}

impl<R, C, T> Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    /// Builds a matrix by calling `f(row, column)` for each element. It calls
    /// `f` row by row.
    ///
    /// # Panics
    ///
    /// If `rows * cols` overflows `usize`. Only labeled numbers can cause
    /// this.
    pub fn from_fn_with(rows: R, cols: C, mut f: impl FnMut(usize, usize) -> T) -> Self {
        let width = cols.value();
        // With no columns there are no cells, so `f` and this division never
        // run.
        let cells = Array::build(rows * cols, |k| f(k / width, k % width));
        Matrix { rows, cols, cells }
    }

    /// Moves the cells into a matrix whose dimensions have the types `R2` and
    /// `C2`.
    ///
    /// # Safety
    ///
    /// `rows` and `cols` must hold this matrix's row and column counts.
    #[allow(unsafe_code)]
    pub(crate) unsafe fn relength<R2, C2>(self, rows: R2, cols: C2) -> Matrix<R2, C2, T>
    where
        R2: NatMul<C2>,
        C2: Nat,
    {
        debug_assert_eq!(
            (rows.value(), cols.value()),
            (self.rows.value(), self.cols.value())
        );
        // Rebuilt from the cell count, rather than multiplied again with an
        // overflow check that cannot fail.
        // SAFETY: with the same counts, the product's value is the number of
        // cells.
        let cells = unsafe {
            let count = <Prod<R2, C2> as crate::nat::Nat>::from_number_unchecked(self.cells.len());
            self.cells.relength(count)
        };
        Matrix { rows, cols, cells }
    }

    /// Returns the number of rows.
    pub fn rows(&self) -> R {
        self.rows
    }

    /// Returns the number of columns.
    pub fn cols(&self) -> C {
        self.cols
    }

    /// Returns the element at `(row, column)`, or `None` if either index is
    /// out of range.
    pub fn get(&self, row: usize, column: usize) -> Option<&T> {
        (row < self.rows.value() && column < self.cols.value())
            .then(|| &self.cells[row * self.cols.value() + column])
    }

    /// Returns the element at `(row, column)`.
    ///
    /// # Panics
    ///
    /// If either index is out of range.
    pub fn at(&self, row: usize, column: usize) -> &T {
        self.get(row, column).expect("index in range")
    }
}

impl<R, C, T> Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    T: Add<Output = T> + Mul<Output = T> + Default + Clone,
{
    /// Returns the matrix product: `(R × C) · (K × C2)` is `R × C2`.
    ///
    /// # Errors
    ///
    /// Returns an error if `self` has a different number of columns than
    /// `other` has rows. This is checked at run time.
    ///
    /// - When the types prove `C` and `K` equal, the error type is
    ///   [`Infallible`](core::convert::Infallible), so the call cannot fail.
    /// - Otherwise the error type is
    ///   [`LengthMismatch`](crate::array::LengthMismatch).
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use core::convert::Infallible;
    /// use entype::algebra::{U2, U3};
    /// use entype::matrix::Matrix;
    ///
    /// let a = Matrix::from_fn_with(U2::default(), U3::default(), |r, c| (r * 3 + c) as i32);
    /// let b = Matrix::from_fn_with(U3::default(), U2::default(), |r, c| (r * 2 + c) as i32);
    /// let p: Result<_, Infallible> = a.dot(&b);
    /// assert_eq!(*p.unwrap().at(0, 0), 10);
    /// # }
    /// ```
    pub fn dot<K, C2>(&self, other: &Matrix<K, C2, T>) -> DotResult<R, C, K, C2, T>
    where
        K: NatMul<C2>,
        C2: Nat,
        R: NatMul<C2>,
        C: NatCmp<K>,
        <C as NatCmp<K>>::Out: ZipOutcome,
    {
        let inner = self.cols.value();
        let theirs = other.rows.value();
        if inner != theirs {
            return Err(<<C as NatCmp<K>>::Out as ZipOutcome>::mismatch(
                inner, theirs,
            ));
        }
        Ok(Matrix::from_fn_with(
            self.rows,
            other.cols,
            |row, column| {
                (0..inner).fold(T::default(), |acc, k| {
                    acc + self.at(row, k).clone() * other.at(k, column).clone()
                })
            },
        ))
    }
}

impl<R, C, T> Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    T: Mul<Output = T> + Clone,
{
    /// Returns the Kronecker product: `(R × C) ⊗ (R2 × C2)` is
    /// `(R · R2) × (C · C2)`.
    ///
    /// The types work out the new dimensions. So with labeled numbers, the new
    /// dimensions are labeled numbers made from the same labels.
    pub fn kron<R2, C2>(&self, other: &Matrix<R2, C2, T>) -> Matrix<Prod<R, R2>, Prod<C, C2>, T>
    where
        R2: NatMul<C2>,
        C2: Nat,
        R: NatMul<R2>,
        C: NatMul<C2>,
        Prod<R, R2>: NatMul<Prod<C, C2>>,
    {
        let (r2, c2) = (other.rows.value(), other.cols.value());
        Matrix::from_fn_with(
            self.rows * other.rows,
            self.cols * other.cols,
            |row, column| {
                self.at(row / r2, column / c2).clone() * other.at(row % r2, column % c2).clone()
            },
        )
    }
}

impl<R, C, T> Clone for Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    T: Clone,
{
    fn clone(&self) -> Self {
        Matrix {
            rows: self.rows,
            cols: self.cols,
            cells: self.cells.clone(),
        }
    }
}

impl<R, C, T> PartialEq for Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    T: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        // The shape has to be compared, not just the cells: for a labeled
        // dimension it is not in the type, so a 2x3 and a 3x2 are one
        // type with the same six cells. Comparing cells alone would make `Eq`
        // not an equivalence on exactly the shapes this module exists for.
        self.rows.value() == other.rows.value()
            && self.cols.value() == other.cols.value()
            && self.cells[..] == other.cells[..]
    }
}

impl<R, C, T> Eq for Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    T: Eq,
{
}

impl<R, C, T> core::fmt::Debug for Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Matrix({}x{})", self.rows.value(), self.cols.value())
    }
}
