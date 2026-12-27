//! Reading the elements of a `RowMajor` by evidence, directly or through its
//! view, a row or a column, building one from Rust arrays, and its casts
//! after `if_equal` cost nothing at run time, and its products check nothing.
//!
//! Each function here is compiled in release mode and its LLVM IR checked with
//! `ir-assert`, as in `entype`'s `tests/zero_cost.rs`: for no reachable panic,
//! no calls, no branches, a single basic block and no stack slots
//! (`alloca`s), or for as many of these as a function can meet.

use entype::algebra::*;
use entype::array::Array;
use entype::entype;
use entype::iter::{FixedIterator, range};
use entype::nat::__private::Dynamic;
use entype::proof::{InRange, UsizeBounds};
use entype::scope::__private::{Context, Ctx, RootKey};
use entype::scope::{Rewrite, if_equal};
use entype_matrix::{Matrix, MatrixExt, RewriteMatrix, RowMajor};
use ir_assert::assert_ir;

// `ir-assert` compiles each function at types it can name, so the functions
// below are generic over the context of their labels, and name the labels
// through `entype`'s hidden paths. The tests at the end make the labels with
// `entype!`.

/// The context the generic functions below are compiled at: the one the body
/// of a `#[entype]` function with the root key has.
type Grid = Ctx<'static, RootKey>;

type Rows<Cx> = Dynamic<Cx, U0>;
type Cols<Cx> = Dynamic<Cx, U1>;

// ---------------------------------------------------------------------------
// Casts after `if_equal`
// ---------------------------------------------------------------------------

/// The proof that `Cols` holds the value of `Rows`.
type ColsAreRows<'w, Cx> = Rewrite<'w, Cols<Cx>, Rows<Cx>>;

/// `rows` by `cols` to `rows` by `rows`.
fn cast_matrix<Cx: Context>(
    rw: ColsAreRows<'_, Cx>,
    m: RowMajor<Rows<Cx>, Cols<Cx>, u64>,
) -> RowMajor<Rows<Cx>, Rows<Cx>, u64> {
    rw.matrix(m)
}

/// A static shape: the matrix is only moved.
fn cast_static_matrix<Cx: Context>(
    rw: ColsAreRows<'_, Cx>,
    m: RowMajor<U2, U3, u64>,
) -> RowMajor<U2, U3, u64> {
    rw.matrix(m)
}

#[test]
fn casts_after_if_equal_cost_nothing() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        cast_matrix::<Grid>,
        cast_static_matrix::<Grid>
    );
}

// ---------------------------------------------------------------------------
// Building from Rust arrays, and reading by evidence
// ---------------------------------------------------------------------------

/// `RowMajor::new`: the nested Rust array moves in as it is.
fn matrix_from_rust_arrays(x: [[u32; 3]; 2]) -> RowMajor<U2, U3, u32> {
    RowMajor::new(x)
}

#[test]
fn from_a_rust_array_cannot_panic() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        matrix_from_rust_arrays
    );
    let m = matrix_from_rust_arrays([[1, 2, 3], [4, 5, 6]]);
    assert_eq!((m[(U0, U2)], m[(U1, U0)]), (3, 4));
}

/// A matrix read by static numbers: two loads.
fn matrix_at(m: &RowMajor<U2, U3, u32>) -> u32 {
    m.at(U1, U2).wrapping_add(m[(U0, U1)])
}

/// A matrix of run-time shape read by proofs: a multiply, an add and a load.
fn matrix_by_proofs<Cx: Context>(
    m: &RowMajor<Rows<Cx>, Cols<Cx>, u32>,
    row: InRange<U0, usize, Rows<Cx>>,
    column: InRange<U0, usize, Cols<Cx>>,
) -> u32 {
    m[(row, column)]
}

#[test]
fn matrix_indexing_checks_nothing() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        matrix_at,
        matrix_by_proofs::<Grid>
    );
}

// ---------------------------------------------------------------------------
// Views
// ---------------------------------------------------------------------------

/// An element through the view of the whole matrix: two loads.
fn view_at(m: &RowMajor<U2, U3, u32>) -> u32 {
    m.view().at(U1, U2).wrapping_add(m.view()[(U0, U1)])
}

/// An element of a matrix of run-time shape, through its view, read by
/// proofs.
fn view_by_proofs<Cx: Context>(
    m: &RowMajor<Rows<Cx>, Cols<Cx>, u32>,
    row: InRange<U0, usize, Rows<Cx>>,
    column: InRange<U0, usize, Cols<Cx>>,
) -> u32 {
    m.view()[(row, column)]
}

/// An element of a row, through its `&View`: a multiply, an add and a load.
fn row_at(m: &RowMajor<U3, U4, u32>, i: InRange<U0, usize, U3>) -> u32 {
    m.row(i)[U2]
}

/// An element of a column, through its view.
fn col_at(m: &RowMajor<U3, U4, u32>, j: InRange<U0, usize, U4>) -> u32 {
    m.col(j)[(U2, U0)]
}

/// A row of a matrix of run-time shape, read by proofs.
fn row_by_proofs<Cx: Context>(
    m: &RowMajor<Rows<Cx>, Cols<Cx>, u32>,
    row: InRange<U0, usize, Rows<Cx>>,
    column: InRange<U0, usize, Cols<Cx>>,
) -> u32 {
    m.row(row)[column]
}

/// A column of a matrix of run-time shape, read by proofs.
fn col_by_proofs<Cx: Context>(
    m: &RowMajor<Rows<Cx>, Cols<Cx>, u32>,
    row: InRange<U0, usize, Rows<Cx>>,
    column: InRange<U0, usize, Cols<Cx>>,
) -> u32 {
    *m.col(column).at(row, U0)
}

/// A write through the `&mut View` of a row.
fn row_mut_write(m: &mut RowMajor<U3, U4, u32>, i: InRange<U0, usize, U3>, x: u32) {
    m.row_mut(i)[U1] = x;
}

/// A write through the mutable view of a column.
fn col_mut_write(m: &mut RowMajor<U3, U4, u32>, j: InRange<U0, usize, U4>, x: u32) {
    *m.col_mut(j).at_mut(U2, U0) = x;
}

/// The in-place transpose of a small square matrix: its loops unroll to
/// swaps.
fn t_3(m: RowMajor<U3, U3, u32>) -> RowMajor<U3, U3, u32> {
    m.t()
}

#[test]
fn views_check_nothing() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        view_at,
        view_by_proofs::<Grid>,
        row_at,
        col_at,
        row_by_proofs::<Grid>,
        col_by_proofs::<Grid>,
        row_mut_write,
        col_mut_write,
        t_3
    );

    let mut m: RowMajor<U3, U4, u32> = range(Z, U12).map(|k| k as u32).collect();
    let (i, j) = (2.below(U3).unwrap(), 3.below(U4).unwrap());
    assert_eq!((row_at(&m, i), col_at(&m, j)), (10, 11));
    row_mut_write(&mut m, i, 99);
    assert_eq!(m[(U2, U1)], 99);
    col_mut_write(&mut m, j, 77);
    assert_eq!(m[(U2, U3)], 77);
    let s: RowMajor<U2, U3, u32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    assert_eq!(view_at(&s), 6 + 2);
    let s = t_3(range(Z, U9).map(|k| k as u32).collect());
    assert_eq!((s[(U0, U1)], s[(U2, U1)]), (3, 5));
}

// ---------------------------------------------------------------------------
// Products
// ---------------------------------------------------------------------------
//
// At these sizes the steps are not all inlined, so a check left inside one
// would show.

/// `dot` of static shapes: the types prove the inner sizes equal, and the
/// loops read the cells with no check.
fn matrix_dot(a: &RowMajor<U2, U3, u32>, b: &RowMajor<U3, U2, u32>) -> RowMajor<U2, U2, u32> {
    a.dot(b)
}

/// `from_diag`: the row and column of each cell come from a division with no
/// check for zero.
fn diag_8(d: Array<U8, u32>) -> RowMajor<U8, U8, u32> {
    RowMajor::from_diag(U8::default(), U8::default(), d)
}

/// `kron`: likewise.
fn kron_3(a: &RowMajor<U3, U3, u32>, b: &RowMajor<U3, U3, u32>) -> RowMajor<U9, U9, u32> {
    a.kron(b)
}

#[test]
fn products_cannot_panic() {
    // A loop has branches; what matters is that no check is left.
    assert_ir!(no_panic & calls.len().eq(0), matrix_dot);
    // The builder of the storage may be left a call here; it cannot panic.
    assert_ir!(no_panic, diag_8, kron_3);

    let s: RowMajor<U2, U3, u32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    let t: RowMajor<U3, U2, u32> = RowMajor::new([[1, 0], [0, 1], [1, 1]]);
    assert_eq!(matrix_dot(&s, &t), RowMajor::new([[4, 5], [10, 11]]));
    let d = diag_8(range(Z, U8).map(|i| i as u32 + 1).collect());
    assert_eq!((d[(U7, U7)], d[(U7, U6)]), (8, 0));
    let m: RowMajor<U3, U3, u32> = range(Z, U9).map(|i| i as u32).collect();
    let k = kron_3(&m, &m);
    assert_eq!(k[(U8, U8)], 8 * 8);
    assert_eq!(k[(U4, U5)], m[(U1, U1)] * m[(U1, U2)]);
}

// ---------------------------------------------------------------------------
// Through `dyn`
// ---------------------------------------------------------------------------
//
// The elements are read by indirect calls, which `ir-assert` does not follow:
// these show that `at` and `dot` add no check of their own.

/// `at` on a `dyn Matrix`: an indirect call and a load.
fn dyn_at(m: &dyn Matrix<Rows = U2, Cols = U3, Elem = u32>) -> u32 {
    *m.at(U1, U2)
}

/// `dot` of two `dyn Matrix`.
fn dyn_dot(
    a: &dyn Matrix<Rows = U2, Cols = U3, Elem = u32>,
    b: &dyn Matrix<Rows = U3, Cols = U2, Elem = u32>,
) -> RowMajor<U2, U2, u32> {
    a.dot(b)
}

#[test]
fn through_dyn_nothing_is_checked() {
    assert_ir!(no_panic & branches.len().eq(0), dyn_at);
    assert_ir!(no_panic, dyn_dot);

    let s: RowMajor<U2, U3, u32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    let t: RowMajor<U3, U2, u32> = RowMajor::new([[1, 0], [0, 1], [1, 1]]);
    assert_eq!(dyn_at(&s), 6);
    assert_eq!(dyn_dot(&s, &t), RowMajor::new([[4, 5], [10, 11]]));
}

// ---------------------------------------------------------------------------
// And they compute what they claim
// ---------------------------------------------------------------------------

#[test]
#[entype]
fn the_functions_compute_what_they_claim() {
    let s: RowMajor<U2, U3, u32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    assert_eq!(matrix_at(&s), 6 + 2);

    let n = entype!({ 4 });
    let m = entype!({ 2 });
    let g = RowMajor::from_fn_with(n, m, |r, c| (r * 10 + c) as u32);
    let (row, column) = (3.below(n).unwrap(), 1.below(m).unwrap());
    assert_eq!(matrix_by_proofs(&g, row, column), 31);
    assert_eq!(view_by_proofs(&g, row, column), 31);
    assert_eq!(row_by_proofs(&g, row, column), 31);
    assert_eq!(col_by_proofs(&g, row, column), 31);

    {
        let rows = entype!({ 2 });
        let cols = entype!({ 2 });
        let m = RowMajor::from_fn_with(rows, cols, |r, c| (r * 2 + c) as u64);
        let fixed_m =
            RowMajor::from_fn_with(U2::default(), U3::default(), |r, c| (r * 3 + c) as u64);
        if_equal(rows, cols, |rw| {
            let m = cast_matrix(rw, m);
            let one = 1.below(m.nrows()).unwrap();
            assert_eq!(*m.at(one, one), 3);
            assert_eq!(*cast_static_matrix(rw, fixed_m).at(U1, U2), 5);
        })
        .unwrap();
    };
}
