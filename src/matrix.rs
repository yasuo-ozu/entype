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
//! [`dot`](Matrix::dot) takes a matrix whose rows have the type of this one's
//! columns, so the inner sizes are one number and the product cannot fail:
//!
//! ```
//! # #[cfg(feature = "alloc")] {
//! use entype::algebra::{U1, U2, U3};
//! use entype::matrix::Matrix;
//! use entype::nat::Nat;
//!
//! // Static numbers: 2×3 · 3×2 is 2×2.
//! let a = Matrix::from_fn_with(U2::default(), U3::default(), |r, c| r * 3 + c);
//! let b = Matrix::from_fn_with(U3::default(), U2::default(), |r, c| r * 2 + c);
//! assert_eq!(*a.dot(&b).at(U1, U1), 40);
//!
//! // Labeled numbers: rows×cols · cols×rows is rows×rows. `m.dot(&m)` does
//! // not compile: `cols` and `rows` are two numbers.
//! # #[cfg(feature = "macros")] {
//! #[entype::entype]
//! fn labeled(r: usize, c: usize) -> usize {
//!     let rows = entype!(r);
//!     let cols = entype!(c);
//!     let m = Matrix::from_fn_with(rows, cols, |r, c| r + c);
//!     let t = Matrix::from_fn_with(cols, rows, |r, c| r * c);
//!     m.dot(&t).cols().value()
//! }
//! assert_eq!(labeled(2, 3), 2);
//! # }
//!
//! // `kron` multiplies the dimensions: 2×3 ⊗ 3×2 is 6×6.
//! let k = a.kron(&b);
//! assert_eq!((k.rows().value(), k.cols().value()), (6, 6));
//! # }
//! ```

#![cfg(feature = "alloc")]

use crate::algebra::{Min, NatMin, NatMul, Prod, U0};
use crate::array::{Array, FixedIter, FixedIterMut};
use crate::iter::{FixedIterator, FromFixedIterator, IntoFixedIterator};
use crate::nat::{Nat, Static};
use crate::proof::{Side, Within};
use alloc::boxed::Box;
use core::mem::MaybeUninit;
use core::ops::{Add, Mul};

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
    #[allow(unsafe_code)]
    pub fn from_fn_with(rows: R, cols: C, f: impl FnMut(usize, usize) -> T) -> Self {
        // SAFETY: `build` runs it once for each of the `rows * cols` cells.
        let cells = Array::build(rows * cols, unsafe { by_index(cols.value(), f) });
        Matrix { rows, cols, cells }
    }

    /// Builds a matrix from the items of `items`, row by row. Its count must
    /// be `rows * cols` by type.
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U0, U1, U2, U3, U6, Z};
    /// use entype::iter::{FixedIterator, range};
    /// use entype::matrix::Matrix;
    ///
    /// let m = Matrix::shape(U2::default(), U3::default(), range(Z, U6::default()));
    /// assert_eq!(*m.at(U1, U0), 3);
    /// # }
    /// ```
    pub fn shape<I>(rows: R, cols: C, items: I) -> Self
    where
        I: IntoFixedIterator<Item = T, COUNT = Prod<R, C>>,
    {
        let cells: Array<Prod<R, C>, T> = items.into_fixed_iter().collect();
        debug_assert_eq!(cells.len(), rows.value() * cols.value());
        Matrix { rows, cols, cells }
    }

    /// Builds a matrix of `T::default()`, which is zero for the number types.
    pub fn zeros(rows: R, cols: C) -> Self
    where
        T: Default,
    {
        Matrix::from_fn_with(rows, cols, |_, _| T::default())
    }

    /// Builds a matrix of `T::from(true)`, which is one for the number types.
    pub fn ones(rows: R, cols: C) -> Self
    where
        T: From<bool>,
    {
        Matrix::from_fn_with(rows, cols, |_, _| T::from(true))
    }

    /// Builds a matrix with ones on the diagonal and zeros elsewhere: the
    /// element at `(row, column)` is `T::from(row == column)`.
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U1, U2, U3};
    /// use entype::matrix::Matrix;
    ///
    /// let i: Matrix<U2, U3, f64> = Matrix::eye(U2::default(), U3::default());
    /// assert_eq!((*i.at(U1, U1), *i.at(U1, U2)), (1.0, 0.0));
    /// # }
    /// ```
    pub fn eye(rows: R, cols: C) -> Self
    where
        T: From<bool>,
    {
        Matrix::from_fn_with(rows, cols, |r, c| T::from(r == c))
    }

    /// Builds a matrix with the items of `diag` on the diagonal and
    /// `T::default()` elsewhere. The count of `diag` must be the smaller of
    /// `rows` and `cols` by type, so this compiles only where the types show
    /// which is smaller. See [`NatMin`].
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U1, U2, U3};
    /// use entype::array::Array;
    /// use entype::matrix::Matrix;
    ///
    /// let d: Array<U2, i32> = [5, 7].into();
    /// let m = Matrix::from_diag(U2::default(), U3::default(), d);
    /// assert_eq!((*m.at(U1, U1), *m.at(U1, U2)), (7, 0));
    /// # }
    /// ```
    #[allow(unsafe_code)]
    pub fn from_diag<I>(rows: R, cols: C, diag: I) -> Self
    where
        R: NatMin<C>,
        I: IntoFixedIterator<Item = T, COUNT = Min<R, C>>,
        T: Default,
    {
        // SAFETY: `from_fn_with` calls the closure once per cell, row by row,
        // and the diagonal has as many cells as the smaller count: the count
        // of `diag`, which came by value.
        Matrix::from_fn_with(rows, cols, unsafe { diag_cells(diag.into_fixed_iter()) })
    }

    /// Builds a matrix in a box, calling `f(row, column)` for each element,
    /// row by row. For a static shape, each element goes straight to its
    /// place, so the matrix is never on the stack.
    ///
    /// # Panics
    ///
    /// If `rows * cols` overflows `usize`. Only labeled numbers can cause
    /// this.
    #[allow(unsafe_code)]
    fn from_fn_with_boxed(rows: R, cols: C, f: impl FnMut(usize, usize) -> T) -> Box<Self> {
        let width = cols.value();
        let len = rows * cols;
        let mut matrix = Box::<Self>::new_uninit();
        let ptr = matrix.as_mut_ptr();
        // SAFETY: `ptr` points to memory for a `Self`, so each field can be
        // written, and `MaybeUninit<X>` has the layout of `X`. Writing all
        // three initializes the matrix. If `f` panics, `write_from_fn` drops
        // what it wrote, and the box is freed without dropping.
        // `write_from_fn` runs `by_index`'s result once per cell.
        unsafe {
            (&raw mut (*ptr).rows).write(rows);
            (&raw mut (*ptr).cols).write(cols);
            let cells = &mut *(&raw mut (*ptr).cells).cast::<MaybeUninit<Array<Prod<R, C>, T>>>();
            Array::write_from_fn(cells, len, by_index(width, f));
            matrix.assume_init()
        }
    }

    /// [`shape`](Self::shape), built in a box. For a static shape, the
    /// matrix is never on the stack.
    #[allow(unsafe_code)]
    pub fn shape_boxed<I>(rows: R, cols: C, items: I) -> Box<Self>
    where
        I: IntoFixedIterator<Item = T, COUNT = Prod<R, C>>,
    {
        let mut items = items.into_fixed_iter();
        // SAFETY: `items` came by value, and `from_fn_with_boxed` calls this
        // once per cell: `rows * cols` times, the count of `items`.
        Matrix::from_fn_with_boxed(rows, cols, |_, _| unsafe { items.next_unchecked() })
    }

    /// [`eye`](Self::eye), built in a box. For a static shape, the matrix is
    /// never on the stack.
    pub fn eye_boxed(rows: R, cols: C) -> Box<Self>
    where
        T: From<bool>,
    {
        Matrix::from_fn_with_boxed(rows, cols, |r, c| T::from(r == c))
    }

    /// [`from_diag`](Self::from_diag), built in a box. For a static shape,
    /// the matrix is never on the stack.
    #[allow(unsafe_code)]
    pub fn from_diag_boxed<I>(rows: R, cols: C, diag: I) -> Box<Self>
    where
        R: NatMin<C>,
        I: IntoFixedIterator<Item = T, COUNT = Min<R, C>>,
        T: Default,
    {
        // SAFETY: as for `from_diag`: `from_fn_with_boxed` calls the closure
        // once per cell, row by row.
        Matrix::from_fn_with_boxed(rows, cols, unsafe { diag_cells(diag.into_fixed_iter()) })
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

    /// Returns the element at `(row, column)`. Each index is evidence that it
    /// is below its count, as for indexing an [`Array`]: a number whose type
    /// is smaller, or a proof [`InRange`](crate::proof::InRange). There is no
    /// bounds check.
    #[allow(unsafe_code)]
    pub fn at<P, Q>(&self, row: P, column: Q) -> &T
    where
        P: Within<U0, R>,
        Q: Within<U0, C>,
    {
        let k = self.offset(row, column);
        // SAFETY: `offset` is below the number of cells.
        unsafe { (*self.cells).get_unchecked(k) }
    }

    /// Returns the element at `(row, column)` mutably. See [`at`](Self::at).
    #[allow(unsafe_code)]
    pub fn at_mut<P, Q>(&mut self, row: P, column: Q) -> &mut T
    where
        P: Within<U0, R>,
        Q: Within<U0, C>,
    {
        let k = self.offset(row, column);
        // SAFETY: `offset` is below the number of cells.
        unsafe { (*self.cells).get_unchecked_mut(k) }
    }

    /// The position of `(row, column)` in the cells. It is below their
    /// number: `Within` is sealed, so as for indexing an `Array`, `row` is
    /// below the row count and `column` below the column count. Then
    /// `row * cols + column` is at most `(rows - 1) * cols + cols - 1`, which
    /// is below `rows * cols`.
    fn offset<P: Within<U0, R>, Q: Within<U0, C>>(&self, row: P, column: Q) -> usize {
        let (row, column) = (row.n().to_usize(), column.n().to_usize());
        debug_assert!(row < self.rows.value() && column < self.cols.value());
        row * self.cols.value() + column
    }

    /// The element at `(row, column)`, for this module's loops over plain
    /// indices. There is no bounds check.
    ///
    /// # Safety
    ///
    /// `row` is below the row count, and `column` below the column count.
    #[allow(unsafe_code)]
    unsafe fn cell(&self, row: usize, column: usize) -> &T {
        debug_assert!(row < self.rows.value() && column < self.cols.value());
        // SAFETY: then `row * cols + column` is below `rows * cols`, the
        // number of cells, as for `offset`.
        unsafe { (*self.cells).get_unchecked(row * self.cols.value() + column) }
    }

    /// Calls `f` on each element, row by row, and returns a matrix of the
    /// same shape.
    pub fn map<T2>(self, f: impl FnMut(T) -> T2) -> Matrix<R, C, T2> {
        let Matrix { rows, cols, cells } = self;
        let cells = cells.into_fixed_iter().map(f).collect();
        Matrix { rows, cols, cells }
    }

    /// Returns a matrix of the same cells, row by row, with `rows` rows and
    /// `cols` columns. `rows * cols` must be the same number by type.
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U0, U1, U2, U3};
    /// use entype::matrix::Matrix;
    ///
    /// let m: Matrix<U2, U3, i32> = Matrix::new([[1, 2, 3], [4, 5, 6]]);
    /// let t = m.reshape(U3::default(), U2::default());
    /// assert_eq!((*t.at(U1, U0), *t.at(U2, U1)), (3, 6));
    /// # }
    /// ```
    pub fn reshape<R2, C2>(self, rows: R2, cols: C2) -> Matrix<R2, C2, T>
    where
        R2: NatMul<C2> + Mul<C2, Output = Prod<R, C>>,
        C2: Nat,
    {
        Matrix {
            rows,
            cols,
            cells: self.cells,
        }
    }
}

/// `f`, called with the index of a cell instead of its row and column, for a
/// matrix of `width` columns stored row by row.
///
/// # Safety
///
/// The result runs only for a cell. With no columns there are no cells, so
/// `width` is not zero whenever it runs.
#[allow(unsafe_code)]
unsafe fn by_index<T>(
    width: usize,
    mut f: impl FnMut(usize, usize) -> T,
) -> impl FnMut(usize) -> T {
    move |k| {
        // SAFETY: the caller runs this only for a cell, so `width` is not
        // zero: the division needs no check.
        unsafe { core::hint::assert_unchecked(width != 0) };
        f(k / width, k % width)
    }
}

/// The cells of [`Matrix::from_diag`], row by row: the items of `diag` on the
/// diagonal, and `T::default()` elsewhere.
///
/// # Safety
///
/// The result is called once per cell, row by row, of a matrix whose diagonal
/// has `diag.count()` cells, and `diag` has not been advanced.
#[allow(unsafe_code)]
unsafe fn diag_cells<T: Default, I: FixedIterator<Item = T>>(
    mut diag: I,
) -> impl FnMut(usize, usize) -> T {
    move |r, c| {
        if r == c {
            // SAFETY: row by row, the cells `(k, k)` come once each, in order
            // of `k`, and the caller makes them `diag.count()` in all.
            unsafe { diag.next_unchecked() }
        } else {
            T::default()
        }
    }
}

impl<R, C, T> Matrix<R, C, T>
where
    R: Static + NatMul<C>,
    C: Static,
{
    /// Builds a matrix from a Rust array of rows. Its lengths must be `R` and
    /// `C`.
    ///
    /// The types do not follow from the array, so give them, as in
    /// `Matrix<U2, U3, i32>`.
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U0, U1, U2, U3};
    /// use entype::matrix::Matrix;
    ///
    /// let m: Matrix<U2, U3, i32> = Matrix::new([[1, 2, 3], [4, 5, 6]]);
    /// assert_eq!(*m.at(U1, U0), 4);
    /// # }
    /// ```
    ///
    /// ```compile_fail,E0080
    /// use entype::algebra::{U2, U3};
    /// use entype::matrix::Matrix;
    ///
    /// let m: Matrix<U2, U3, i32> = Matrix::new([[1, 2], [3, 4]]); // 2 is not 3
    /// ```
    ///
    /// The check runs when the code is built, like every `const` check on a
    /// generic parameter. So `cargo build` reports the error, but `cargo check`
    /// does not.
    // Zero cost: the nested array moves in as it is. `tests/zero_cost.rs`
    // checks it.
    #[allow(unsafe_code)]
    pub fn new<const RN: usize, const CN: usize>(rows: [[T; CN]; RN]) -> Self
    where
        Prod<R, C>: Static,
    {
        const {
            assert!(
                R::USIZE == RN && C::USIZE == CN && Prod::<R, C>::USIZE == RN * CN,
                "the Rust array's lengths are not the `Matrix`'s"
            );
        }
        // SAFETY: `[[T; CN]; RN]` lays out its `RN * CN` elements in a row,
        // row by row, as `[T; RN * CN]` does. `RN` and `CN` are `R` and `C`,
        // and `Prod<R, C>` is `RN * CN`, all checked above.
        let cells = unsafe { Array::cast_from(rows) };
        Matrix {
            rows: R::default(),
            cols: C::default(),
            cells,
        }
    }
}

impl<R, C, T> Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    T: Add<Output = T> + Mul<Output = T> + Default + Clone,
{
    /// Returns the matrix product: `(R × C) · (C × C2)` is `R × C2`.
    ///
    /// The rows of `other` have the type `C` of the columns of `self`, so they
    /// are one number: the product cannot fail, and nothing is checked at run
    /// time. Where the types do not show that, check it on purpose first, as
    /// with [`if_equal`](crate::scope::if_equal).
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U0, U2, U3};
    /// use entype::matrix::Matrix;
    ///
    /// let a = Matrix::from_fn_with(U2::default(), U3::default(), |r, c| (r * 3 + c) as i32);
    /// let b = Matrix::from_fn_with(U3::default(), U2::default(), |r, c| (r * 2 + c) as i32);
    /// assert_eq!(*a.dot(&b).at(U0, U0), 10);
    /// # }
    /// ```
    #[allow(unsafe_code)]
    pub fn dot<C2>(&self, other: &Matrix<C, C2, T>) -> Matrix<R, C2, T>
    where
        C: NatMul<C2>,
        C2: Nat,
        R: NatMul<C2>,
    {
        let inner = self.cols.value();
        Matrix::from_fn_with(self.rows, other.cols, |row, column| {
            (0..inner).fold(T::default(), |acc, k| {
                // SAFETY: `row` and `column` are below the rows of `self`
                // and the columns of `other`, as `from_fn_with` gives
                // them. `k` is below `inner`: the columns of `self`, and
                // the rows of `other`, which have the same type `C`, so
                // the same value.
                let (a, b) = unsafe { (self.cell(row, k), other.cell(k, column)) };
                acc + a.clone() * b.clone()
            })
        })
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
    #[allow(unsafe_code)]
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
                // SAFETY: with `R2` or `C2` zero there are no cells, so this
                // never runs: the divisions need no check.
                unsafe { core::hint::assert_unchecked(r2 != 0 && c2 != 0) };
                // SAFETY: `row` is below `R * R2`, so `row / r2` is below `R`
                // and `row % r2` below `R2`, and likewise for the columns.
                let (a, b) = unsafe {
                    (
                        self.cell(row / r2, column / c2),
                        other.cell(row % r2, column % c2),
                    )
                };
                a.clone() * b.clone()
            },
        )
    }
}

/// Indexes the matrix by `(row, column)`, as [`at`](Matrix::at) does: by
/// evidence that each index is below its count, with no bounds check.
// Zero cost: a multiply, an add and a load, with no bounds check.
// `tests/zero_cost.rs` checks it for static and run-time shapes.
impl<R, C, T, P, Q> core::ops::Index<(P, Q)> for Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    P: Within<U0, R>,
    Q: Within<U0, C>,
{
    type Output = T;

    #[inline(always)]
    fn index(&self, (row, column): (P, Q)) -> &T {
        self.at(row, column)
    }
}

// Zero cost, as for `Index`.
impl<R, C, T, P, Q> core::ops::IndexMut<(P, Q)> for Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    P: Within<U0, R>,
    Q: Within<U0, C>,
{
    #[inline(always)]
    fn index_mut(&mut self, (row, column): (P, Q)) -> &mut T {
        self.at_mut(row, column)
    }
}

/// Moves the elements out, row by row, as a [`FixedIterator`] of count
/// `R * C`.
impl<R, C, T> IntoFixedIterator for Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    type Item = T;
    type COUNT = Prod<R, C>;
    type IntoFixedIter = <Array<Prod<R, C>, T> as IntoFixedIterator>::IntoFixedIter;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.cells.into_fixed_iter()
    }
}

/// Iterates over the elements by reference, row by row.
impl<'a, R, C, T> IntoFixedIterator for &'a Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    type Item = &'a T;
    type COUNT = Prod<R, C>;
    type IntoFixedIter = FixedIter<'a, Prod<R, C>, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.cells.fixed_iter()
    }
}

/// Iterates over the elements by mutable reference, row by row.
impl<'a, R, C, T> IntoFixedIterator for &'a mut Matrix<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    type Item = &'a mut T;
    type COUNT = Prod<R, C>;
    type IntoFixedIter = FixedIterMut<'a, Prod<R, C>, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.cells.fixed_iter_mut()
    }
}

/// Collects `R * C` items, row by row, as [`Matrix::shape`] does. The
/// dimensions must be static: a labeled one has no value to take from its
/// type.
impl<R, C, T> FromFixedIterator<T, Prod<R, C>> for Matrix<R, C, T>
where
    R: Static + NatMul<C>,
    C: Static,
{
    fn from_fixed_iter<I: FixedIterator<Item = T, COUNT = Prod<R, C>>>(iter: I) -> Self {
        Matrix::shape(R::default(), C::default(), iter)
    }
}

/// Collects `R * C` items, row by row, into a boxed matrix of static
/// dimensions, built in place as [`Matrix::shape_boxed`] does.
impl<R, C, T> FromFixedIterator<T, Prod<R, C>> for Box<Matrix<R, C, T>>
where
    R: Static + NatMul<C>,
    C: Static,
{
    fn from_fixed_iter<I: FixedIterator<Item = T, COUNT = Prod<R, C>>>(iter: I) -> Self {
        Matrix::shape_boxed(R::default(), C::default(), iter)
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
        // One type holds one value, so the shapes are equal: only the cells
        // are compared.
        *self.cells == *other.cells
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
