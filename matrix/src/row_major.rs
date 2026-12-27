//! [`RowMajor`]: a matrix stored row by row in one `Array`, and
//! [`RowMajorView`], what it derefs to.

use crate::axis::{Concatenate, Stack};
use crate::{
    Lanes, LanesMut, Matrix, MatrixExt, MatrixMut, MatrixView, MatrixViewMut, RowViews,
    RowViewsMut, axis, cells,
};
use alloc::boxed::Box;
use core::mem::ManuallyDrop;
use core::ops::{Deref, DerefMut, Mul};
use entype::algebra::{Min, NatAdd, NatMin, NatMul, Prod, Sum, U0, U1, Z};
use entype::array::{Array, FixedIter, FixedIterMut, View};
use entype::iter::{FixedIterator, FromFixedIterator, IntoFixedIterator, range};
use entype::nat::{Nat, Static};
use entype::proof::{Side, Within};

/// A matrix of `T` with `R` rows and `C` columns, stored row by row in one
/// [`Array`] of length `R * C`.
///
/// When `R * C` is a static number, the elements are stored inline, laid out
/// as `[T; R * C]`. When it is a labeled number, they are in one heap buffer.
pub struct RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    // Kept beside `cells`: the product alone does not say which factor is
    // which, nor, when it is zero, what the other one was.
    pub(crate) rows: R,
    pub(crate) cols: C,
    pub(crate) cells: Array<Prod<R, C>, T>,
}

impl<R, C, T> RowMajor<R, C, T>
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
        // SAFETY: `collect` runs it once for each of the `rows * cols` cells.
        let f = unsafe { by_index(cols.value(), f) };
        let cells = range(Z, rows * cols).map(f).collect();
        RowMajor { rows, cols, cells }
    }

    /// Builds a matrix from the items of `items`, row by row. Its count must
    /// be `rows * cols` by type.
    ///
    /// ```
    /// use entype::algebra::{U0, U1, U2, U3, U6, Z};
    /// use entype::iter::range;
    /// use entype_matrix::{MatrixExt, RowMajor};
    ///
    /// let m = RowMajor::shape(U2::default(), U3::default(), range(Z, U6::default()));
    /// assert_eq!(*m.at(U1, U0), 3);
    /// ```
    pub fn shape<I>(rows: R, cols: C, items: I) -> Self
    where
        I: IntoFixedIterator<Item = T, COUNT = Prod<R, C>>,
    {
        let cells: Array<Prod<R, C>, T> = items.into_fixed_iter().collect();
        debug_assert_eq!(cells.len(), rows.value() * cols.value());
        RowMajor { rows, cols, cells }
    }

    /// Builds a matrix of `T::default()`, which is zero for the number types.
    pub fn zeros(rows: R, cols: C) -> Self
    where
        T: Default,
    {
        RowMajor::from_fn_with(rows, cols, |_, _| T::default())
    }

    /// Builds a matrix of `T::from(true)`, which is one for the number types.
    pub fn ones(rows: R, cols: C) -> Self
    where
        T: From<bool>,
    {
        RowMajor::from_fn_with(rows, cols, |_, _| T::from(true))
    }

    /// Builds a matrix with ones on the diagonal and zeros elsewhere: the
    /// element at `(row, column)` is `T::from(row == column)`.
    ///
    /// ```
    /// use entype::algebra::{U1, U2, U3};
    /// use entype_matrix::{MatrixExt, RowMajor};
    ///
    /// let i: RowMajor<U2, U3, f64> = RowMajor::eye(U2::default(), U3::default());
    /// assert_eq!((*i.at(U1, U1), *i.at(U1, U2)), (1.0, 0.0));
    /// ```
    pub fn eye(rows: R, cols: C) -> Self
    where
        T: From<bool>,
    {
        RowMajor::from_fn_with(rows, cols, |r, c| T::from(r == c))
    }

    /// Builds a matrix with the items of `diag` on the diagonal and
    /// `T::default()` elsewhere. The count of `diag` must be the smaller of
    /// `rows` and `cols` by type, so this compiles only where the types show
    /// which is smaller. See `NatMin`.
    ///
    /// ```
    /// use entype::algebra::{U1, U2, U3};
    /// use entype::array::Array;
    /// use entype_matrix::{MatrixExt, RowMajor};
    ///
    /// let d: Array<U2, i32> = [5, 7].into();
    /// let m = RowMajor::from_diag(U2::default(), U3::default(), d);
    /// assert_eq!((*m.at(U1, U1), *m.at(U1, U2)), (7, 0));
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
        RowMajor::from_fn_with(rows, cols, unsafe { diag_cells(diag.into_fixed_iter()) })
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
        // written, and writing all three initializes the matrix. If `f`
        // panics, `write_in_place` drops what it wrote, and the box is freed
        // without dropping. `write_in_place` runs `by_index`'s result once per
        // cell.
        unsafe {
            (&raw mut (*ptr).rows).write(rows);
            (&raw mut (*ptr).cols).write(cols);
            cells::write_in_place(&raw mut (*ptr).cells, len, by_index(width, f));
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
        RowMajor::from_fn_with_boxed(rows, cols, |_, _| unsafe { items.next_unchecked() })
    }

    /// [`eye`](Self::eye), built in a box. For a static shape, the matrix is
    /// never on the stack.
    pub fn eye_boxed(rows: R, cols: C) -> Box<Self>
    where
        T: From<bool>,
    {
        RowMajor::from_fn_with_boxed(rows, cols, |r, c| T::from(r == c))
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
        RowMajor::from_fn_with_boxed(rows, cols, unsafe { diag_cells(diag.into_fixed_iter()) })
    }

    /// Calls `f` on each element, row by row, and returns a matrix of the
    /// same shape.
    pub fn map<T2>(self, f: impl FnMut(T) -> T2) -> RowMajor<R, C, T2> {
        let RowMajor { rows, cols, cells } = self;
        let cells = cells.into_fixed_iter().map(f).collect();
        RowMajor { rows, cols, cells }
    }

    /// Returns a matrix of the same cells, row by row, with `rows` rows and
    /// `cols` columns. `rows * cols` must be the same number by type.
    ///
    /// ```
    /// use entype::algebra::{U0, U1, U2, U3};
    /// use entype_matrix::{MatrixExt, RowMajor};
    ///
    /// let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    /// let t = m.reshape(U3::default(), U2::default());
    /// assert_eq!((*t.at(U1, U0), *t.at(U2, U1)), (3, 6));
    /// ```
    pub fn reshape<R2, C2>(self, rows: R2, cols: C2) -> RowMajor<R2, C2, T>
    where
        R2: NatMul<C2> + Mul<C2, Output = Prod<R, C>>,
        C2: Nat,
    {
        RowMajor {
            rows,
            cols,
            cells: self.cells,
        }
    }

    /// Returns the transpose, made in place: the elements move within the
    /// storage this matrix has, with nothing allocated. It is `Self` when the
    /// matrix is square.
    ///
    /// ```
    /// use entype::algebra::{U2, U3};
    /// use entype_matrix::RowMajor;
    ///
    /// let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    /// assert_eq!(m.t(), RowMajor::<U3, U2, i32>::new([[1, 4], [2, 5], [3, 6]]));
    /// ```
    pub fn t(self) -> RowMajor<C, R, T>
    where
        C: NatMul<R> + Mul<R, Output = Prod<R, C>>,
    {
        let RowMajor {
            rows,
            cols,
            mut cells,
        } = self;
        cells::transpose(&mut cells, rows.value(), cols.value());
        RowMajor {
            rows: cols,
            cols: rows,
            cells,
        }
    }

    /// Adds `row` below the last row. It is any [`IntoFixedIterator`] of `C`
    /// items by type, such as an `Array` or a Rust array.
    ///
    /// ```
    /// use entype::algebra::{U1, U2, U3};
    /// use entype_matrix::RowMajor;
    ///
    /// let m: RowMajor<U1, U3, i32> = RowMajor::new([[1, 2, 3]]);
    /// let m: RowMajor<U2, U3, i32> = m.push_row([4, 5, 6]);
    /// assert_eq!(m, RowMajor::new([[1, 2, 3], [4, 5, 6]]));
    /// ```
    #[allow(unsafe_code)]
    pub fn push_row<I>(self, row: I) -> RowMajor<Sum<R, U1>, C, T>
    where
        R: NatAdd<U1>,
        Sum<R, U1>: NatMul<C>,
        I: IntoFixedIterator<Item = T, COUNT = C>,
    {
        let RowMajor { rows, cols, cells } = self;
        let last = rows.value();
        let (a, b) = (cells.into_fixed_iter(), row.into_fixed_iter());
        // SAFETY: row by row, the first `R` rows take `R * C` cells, the count
        // of `a`, and the last row `C`, the count of `b`.
        unsafe { join(rows + U1, cols, a, b, |r, _| r < last) }
    }

    /// Adds `column` after the last column. It is any [`IntoFixedIterator`]
    /// of `R` items by type. See [`push_row`](Self::push_row).
    #[allow(unsafe_code)]
    pub fn push_column<I>(self, column: I) -> RowMajor<R, Sum<C, U1>, T>
    where
        C: NatAdd<U1>,
        R: NatMul<Sum<C, U1>>,
        I: IntoFixedIterator<Item = T, COUNT = R>,
    {
        let RowMajor { rows, cols, cells } = self;
        let last = cols.value();
        let (a, b) = (cells.into_fixed_iter(), column.into_fixed_iter());
        // SAFETY: in each of the `R` rows, the first `C` columns take cells of
        // `a`, and the last one a cell of `b`: `R * C` and `R`, their counts.
        unsafe { join(rows, cols + U1, a, b, |_, c| c < last) }
    }

    /// Joins `other` to this matrix: below it along [`axis::Rows`], and to
    /// its right along [`axis::Cols`]. The other count must be the same
    /// number by type, and the joined one is the sum.
    ///
    /// ```
    /// use entype::algebra::{U1, U2, U3};
    /// use entype_matrix::{RowMajor, axis};
    ///
    /// let a: RowMajor<U2, U1, i32> = RowMajor::new([[1], [4]]);
    /// let b: RowMajor<U2, U2, i32> = RowMajor::new([[2, 3], [5, 6]]);
    /// let c: RowMajor<U1, U3, i32> = RowMajor::new([[7, 8, 9]]);
    /// let m = a.concatenate(axis::Cols, b).concatenate(axis::Rows, c);
    /// assert_eq!(m, RowMajor::<U3, U3, i32>::new([[1, 2, 3], [4, 5, 6], [7, 8, 9]]));
    /// ```
    ///
    /// [`axis::Rows`]: crate::axis::Rows
    /// [`axis::Cols`]: crate::axis::Cols
    pub fn concatenate<A, M>(self, axis: A, other: M) -> <Self as Concatenate<A, M>>::Output
    where
        Self: Concatenate<A, M>,
    {
        Concatenate::concatenate(self, axis, other)
    }

    /// Builds a matrix from its rows, along [`axis::Rows`], or its columns,
    /// along [`axis::Cols`]. Each is an [`IntoFixedIterator`] of `len` items
    /// by type. `len` is given: a labeled number has no value to read when
    /// there are no lanes.
    ///
    /// ```
    /// use entype::algebra::{U2, U3};
    /// use entype_matrix::{RowMajor, axis};
    ///
    /// let m: RowMajor<U2, U3, i32> = RowMajor::stack(axis::Cols, U2, [[1, 4], [2, 5], [3, 6]]);
    /// assert_eq!(m, RowMajor::stack(axis::Rows, U3, [[1, 2, 3], [4, 5, 6]]));
    /// ```
    ///
    /// [`axis::Rows`]: crate::axis::Rows
    /// [`axis::Cols`]: crate::axis::Cols
    pub fn stack<A, L, I>(axis: A, len: L, lanes: I) -> Self
    where
        Self: Stack<A, L, I>,
    {
        Stack::stack(axis, len, lanes)
    }
}

/// Builds a `rows × cols` matrix, row by row, taking the cell at
/// `(row, column)` from `a` where `first(row, column)`, and from `b`
/// elsewhere.
///
/// # Safety
///
/// `first` holds for as many cells as the count of `a`, and fails for as many
/// as the count of `b`, and neither has been advanced.
#[allow(unsafe_code)]
pub(crate) unsafe fn join<R: NatMul<C>, C: Nat, T>(
    rows: R,
    cols: C,
    mut a: impl FixedIterator<Item = T>,
    mut b: impl FixedIterator<Item = T>,
    first: impl Fn(usize, usize) -> bool,
) -> RowMajor<R, C, T> {
    RowMajor::from_fn_with(rows, cols, |row, column| {
        // SAFETY: `from_fn_with` calls this once per cell, so by the caller's
        // promise, neither iterator is called more times than its count.
        unsafe {
            if first(row, column) {
                a.next_unchecked()
            } else {
                b.next_unchecked()
            }
        }
    })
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

/// The cells of [`RowMajor::from_diag`], row by row: the items of `diag` on
/// the diagonal, and `T::default()` elsewhere.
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

impl<R, C, T> RowMajor<R, C, T>
where
    R: Static + NatMul<C>,
    C: Static,
{
    /// Builds a matrix from a Rust array of rows. Its lengths must be `R` and
    /// `C`.
    ///
    /// The types do not follow from the array, so give them, as in
    /// `RowMajor<U2, U3, i32>`.
    ///
    /// ```
    /// use entype::algebra::{U0, U1, U2, U3};
    /// use entype_matrix::{MatrixExt, RowMajor};
    ///
    /// let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    /// assert_eq!(*m.at(U1, U0), 4);
    /// ```
    ///
    /// ```compile_fail,E0080
    /// use entype::algebra::{U2, U3};
    /// use entype_matrix::RowMajor;
    ///
    /// let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2], [3, 4]]); // 2 is not 3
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
                "the Rust array's lengths are not the `RowMajor`'s"
            );
            assert!(
                size_of::<[[T; CN]; RN]>() == size_of::<Array<Prod<R, C>, T>>()
                    && align_of::<[[T; CN]; RN]>() == align_of::<Array<Prod<R, C>, T>>(),
                "the Rust array is not laid out as the `Array`"
            );
        }
        let rows = ManuallyDrop::new(rows);
        // SAFETY: `[[T; CN]; RN]` lays out its `RN * CN` elements in a row,
        // row by row, as `[T; RN * CN]` does. `Prod<R, C>` is static, so the
        // `Array` is laid out as `[T; Prod<R, C>]`, and `Prod<R, C>` is
        // `RN * CN`, checked above. `rows` is not dropped, so each element
        // moves once.
        let cells = unsafe {
            core::ptr::read((&*rows as *const [[T; CN]; RN]).cast::<Array<Prod<R, C>, T>>())
        };
        RowMajor {
            rows: R::default(),
            cols: C::default(),
            cells,
        }
    }
}

// SAFETY: `rows` and `cols` are the counts `cells` was built for, so
// `row * cols + column` is below `rows * cols`, the number of cells, for every
// `row` below `rows` and `column` below `cols`.
#[allow(unsafe_code)]
unsafe impl<R, C, T> Matrix for RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    type Rows = R;
    type Cols = C;
    type Elem = T;
    type View = RowMajorView<R, C, T>;

    #[inline(always)]
    fn nrows(&self) -> R {
        self.rows
    }

    #[inline(always)]
    fn ncols(&self) -> C {
        self.cols
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn at_unchecked(&self, row: usize, column: usize) -> &T {
        debug_assert!(row < self.rows.value() && column < self.cols.value());
        // SAFETY: the caller keeps `row` and `column` below the counts, so the
        // position is below the number of cells, as the impl's comment says.
        unsafe { (*self.cells).get_unchecked(row * self.cols.value() + column) }
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    fn view(&self) -> &RowMajorView<R, C, T> {
        // SAFETY: `RowMajorView` is `repr(transparent)` over a `RowMajor`.
        unsafe { &*(self as *const Self as *const RowMajorView<R, C, T>) }
    }
}

// SAFETY: as for `Matrix`.
#[allow(unsafe_code)]
unsafe impl<R, C, T> MatrixMut for RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn at_unchecked_mut(&mut self, row: usize, column: usize) -> &mut T {
        debug_assert!(row < self.rows.value() && column < self.cols.value());
        // SAFETY: as for `at_unchecked`.
        unsafe { (*self.cells).get_unchecked_mut(row * self.cols.value() + column) }
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    fn view_mut(&mut self) -> &mut RowMajorView<R, C, T> {
        // SAFETY: as for `view`.
        unsafe { &mut *(self as *mut Self as *mut RowMajorView<R, C, T>) }
    }
}

/// Derefs to the view of the whole matrix, as an `Array` derefs to its
/// `View`. So the methods of a [`RowMajorView`] are methods of a `RowMajor`.
impl<R, C, T> Deref for RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    type Target = RowMajorView<R, C, T>;

    #[inline(always)]
    fn deref(&self) -> &RowMajorView<R, C, T> {
        self.view()
    }
}

impl<R, C, T> DerefMut for RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut RowMajorView<R, C, T> {
        self.view_mut()
    }
}

/// A [`RowMajor`] in place: what [`view`](Matrix::view) returns, and what a
/// `RowMajor` derefs to. A `&RowMajorView` is one pointer, even when both
/// counts are labeled: the matrix it points to holds them.
///
/// The elements of a row are next to each other in memory, so
/// [`row`](Self::row) returns a `&View` of its `C` elements, which is one
/// pointer when `C` is static. A column is a [`MatrixView`].
///
/// ```
/// use entype::algebra::{U0, U1, U2, U3};
/// use entype_matrix::{MatrixExt, RowMajor};
///
/// let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
/// assert_eq!(m.row(U1)[U2], 6);
/// assert_eq!(*m.col(U2).at(U1, U0), 6);
/// ```
#[repr(transparent)]
pub struct RowMajorView<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    matrix: RowMajor<R, C, T>,
}

impl<R, C, T> RowMajorView<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    /// All the elements, as a view of `R` rows and `C` columns.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn strided(&self) -> MatrixView<'_, R, C, T> {
        let m = &self.matrix;
        // SAFETY: the element at `(row, column)` is the cell
        // `row * cols + column`, borrowed from `self`.
        unsafe { MatrixView::from_raw_parts(m.cells.as_ptr(), m.rows, m.cols, m.cols.value(), 1) }
    }

    /// All the elements, as a mutable view. See [`strided`](Self::strided).
    #[allow(unsafe_code)]
    #[inline(always)]
    fn strided_mut(&mut self) -> MatrixViewMut<'_, R, C, T> {
        let m = &mut self.matrix;
        let (rows, cols) = (m.rows, m.cols);
        // SAFETY: as for `strided`, and the matrix is borrowed mutably for as
        // long as the one view lives.
        unsafe { MatrixViewMut::from_raw_parts(m.cells.as_mut_ptr(), rows, cols, cols.value(), 1) }
    }

    /// Returns one row, as a `View` of its `C` elements. `row` is evidence
    /// that it is below the number of rows, as for [`at`](MatrixExt::at).
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn row<P: Within<U0, R>>(&self, row: P) -> &View<C, T> {
        let m = &self.matrix;
        // SAFETY: `row` is below the number of rows, as for `at`, so its `C`
        // cells start at `row * C`, and are borrowed from `self`.
        unsafe {
            let first = m.cells.as_ptr().add(row.n().to_usize() * m.cols.value());
            cells::view(first, m.cols)
        }
    }

    /// Returns one row, as a mutable `View`. See [`row`](Self::row).
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn row_mut<P: Within<U0, R>>(&mut self, row: P) -> &mut View<C, T> {
        let m = &mut self.matrix;
        let cols = m.cols;
        // SAFETY: as for `row`, and the matrix is borrowed mutably for as
        // long as the one row lives.
        unsafe {
            let first = m.cells.as_mut_ptr().add(row.n().to_usize() * cols.value());
            cells::view_mut(first, cols)
        }
    }

    /// Returns a view of one column. See [`row`](Self::row).
    #[inline(always)]
    pub fn col<Q: Within<U0, C>>(&self, column: Q) -> MatrixView<'_, R, U1, T> {
        self.strided().col(column)
    }

    /// Returns a mutable view of one column. See [`row`](Self::row).
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn col_mut<Q: Within<U0, C>>(&mut self, column: Q) -> MatrixViewMut<'_, R, U1, T> {
        let rows = self.matrix.rows;
        // SAFETY: `column` is below the number of columns, as for `at`, and
        // the matrix is borrowed mutably for as long as the one column lives.
        unsafe { self.strided_mut().block(0, column.n().to_usize(), rows, U1) }
    }

    /// Returns the rows, in order, as a fixed iterator of count `R`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn rows(&self) -> RowViews<'_, R, C, T> {
        let m = &self.matrix;
        // SAFETY: the cells are the `R` rows of `C`, row by row.
        unsafe { RowViews::new(&m.cells, m.rows, m.cols) }
    }

    /// Returns the rows mutably, in order. Each row is a `&mut View` of its
    /// own, so they can all live at once.
    ///
    /// ```
    /// use entype::algebra::{U0, U2};
    /// use entype_matrix::RowMajor;
    ///
    /// let mut m: RowMajor<U2, U2, i32> = RowMajor::new([[1, 2], [3, 4]]);
    /// for (k, row) in m.rows_mut().into_iter().enumerate() {
    ///     row[U0] *= 10 * (k as i32 + 1);
    /// }
    /// assert_eq!(m, RowMajor::new([[10, 2], [60, 4]]));
    /// ```
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn rows_mut(&mut self) -> RowViewsMut<'_, R, C, T> {
        let m = &mut self.matrix;
        let (rows, cols) = (m.rows, m.cols);
        // SAFETY: as for `rows`, and the matrix is borrowed mutably for as
        // long as the rows live.
        unsafe { RowViewsMut::new(m.cells.as_mut_ptr(), rows, cols) }
    }

    /// Returns the views of the columns, in order, as a fixed iterator of
    /// count `C`.
    #[inline(always)]
    pub fn cols(&self) -> Lanes<'_, R, C, T, axis::Cols> {
        self.strided().cols()
    }

    /// Returns the mutable views of the columns, in order. See
    /// [`rows_mut`](Self::rows_mut).
    #[inline(always)]
    pub fn cols_mut(&mut self) -> LanesMut<'_, R, C, T, axis::Cols> {
        LanesMut::new(self.strided_mut())
    }

    /// Returns the transpose, as a view of the same elements.
    #[inline(always)]
    pub fn t(&self) -> MatrixView<'_, C, R, T> {
        self.strided().t()
    }
}

// SAFETY: as for `RowMajor`.
#[allow(unsafe_code)]
unsafe impl<R, C, T> Matrix for RowMajorView<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    type Rows = R;
    type Cols = C;
    type Elem = T;
    type View = Self;

    #[inline(always)]
    fn nrows(&self) -> R {
        self.matrix.rows
    }

    #[inline(always)]
    fn ncols(&self) -> C {
        self.matrix.cols
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn at_unchecked(&self, row: usize, column: usize) -> &T {
        // SAFETY: the caller's promise.
        unsafe { self.matrix.at_unchecked(row, column) }
    }

    #[inline(always)]
    fn view(&self) -> &Self {
        self
    }
}

// SAFETY: as for `RowMajor`.
#[allow(unsafe_code)]
unsafe impl<R, C, T> MatrixMut for RowMajorView<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn at_unchecked_mut(&mut self, row: usize, column: usize) -> &mut T {
        // SAFETY: the caller's promise.
        unsafe { self.matrix.at_unchecked_mut(row, column) }
    }

    #[inline(always)]
    fn view_mut(&mut self) -> &mut Self {
        self
    }
}

/// Indexes the view by `(row, column)`, as [`at`](MatrixExt::at) does.
impl<R, C, T, P, Q> core::ops::Index<(P, Q)> for RowMajorView<R, C, T>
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

impl<R, C, T, P, Q> core::ops::IndexMut<(P, Q)> for RowMajorView<R, C, T>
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

impl<R, C, T> core::fmt::Debug for RowMajorView<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let m = &self.matrix;
        write!(f, "RowMajorView({}x{})", m.rows.value(), m.cols.value())
    }
}

/// Indexes the matrix by `(row, column)`, as [`at`](MatrixExt::at) does: by
/// evidence that each index is below its count, with no bounds check.
// Zero cost: a multiply, an add and a load, with no bounds check.
// `tests/zero_cost.rs` checks it for static and run-time shapes.
impl<R, C, T, P, Q> core::ops::Index<(P, Q)> for RowMajor<R, C, T>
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
impl<R, C, T, P, Q> core::ops::IndexMut<(P, Q)> for RowMajor<R, C, T>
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
impl<R, C, T> IntoFixedIterator for RowMajor<R, C, T>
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
impl<'a, R, C, T> IntoFixedIterator for &'a RowMajor<R, C, T>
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
impl<'a, R, C, T> IntoFixedIterator for &'a mut RowMajor<R, C, T>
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

/// Collects `R * C` items, row by row, as [`RowMajor::shape`] does. The
/// dimensions must be static: a labeled one has no value to take from its
/// type.
impl<R, C, T> FromFixedIterator<T, Prod<R, C>> for RowMajor<R, C, T>
where
    R: Static + NatMul<C>,
    C: Static,
{
    fn from_fixed_iter<I: FixedIterator<Item = T, COUNT = Prod<R, C>>>(iter: I) -> Self {
        RowMajor::shape(R::default(), C::default(), iter)
    }
}

/// Collects `R * C` items, row by row, into a boxed matrix of static
/// dimensions, built in place as [`RowMajor::shape_boxed`] does.
impl<R, C, T> FromFixedIterator<T, Prod<R, C>> for Box<RowMajor<R, C, T>>
where
    R: Static + NatMul<C>,
    C: Static,
{
    fn from_fixed_iter<I: FixedIterator<Item = T, COUNT = Prod<R, C>>>(iter: I) -> Self {
        RowMajor::shape_boxed(R::default(), C::default(), iter)
    }
}

impl<R, C, T> Clone for RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    T: Clone,
{
    fn clone(&self) -> Self {
        RowMajor {
            rows: self.rows,
            cols: self.cols,
            cells: self.cells.clone(),
        }
    }
}

impl<R, C, T> PartialEq for RowMajor<R, C, T>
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

impl<R, C, T> Eq for RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
    T: Eq,
{
}

impl<R, C, T> core::fmt::Debug for RowMajor<R, C, T>
where
    R: NatMul<C>,
    C: Nat,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "RowMajor({}x{})", self.rows.value(), self.cols.value())
    }
}
