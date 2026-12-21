//! The counting that `iter` does in the types costs nothing at run time, and
//! neither do the casts that `if_equal` gives, nor indexing and counting by
//! a proof.
//!
//! Each function here is compiled in release mode and its LLVM IR checked with
//! `ir-assert`. For static lengths, the counts are constants and the checks
//! inside the adapters fold away: what is left calls nothing and cannot panic,
//! like hand-written code over plain arrays.
//!
//! Each function is checked for all of: no reachable panic, no calls, no
//! branches, a single basic block and no stack slots (`alloca`s). Instruction
//! counts are not checked, since they differ between architectures.
//!
//! `.cargo/config.toml` keeps nightly cargo's build-dir layout one that
//! ir-assert 0.1.1 can read.
#![cfg(all(feature = "alloc", feature = "macros"))]

use entype::algebra::*;
use entype::array::{Array, Iter, View, span};
use entype::entype;
use entype::iter::{Counted, FixedIterator, IntoFixedIterator, indices, once, range, repeat};
use entype::matrix::Matrix;
use entype::nat::__private::Dynamic;
use entype::nat::Nat;
use entype::proof::{InRange, UsizeBounds};
use entype::scope::__private::Context;
use entype::scope::__private::{After, Ctx, RootKey};
use entype::scope::{Rewrite, if_equal};
use ir_assert::assert_ir;

// ---------------------------------------------------------------------------
// The counts
// ---------------------------------------------------------------------------

/// The count of a chain is a constant: the arrays are never read.
fn chained_count(a: Array<U3, u32>, b: Array<U4, u32>) -> usize {
    a.into_fixed_iter()
        .chain(b.into_fixed_iter())
        .count()
        .value()
}

/// Counts worked out through `zip`, `take` and `skip` are constants too.
fn adapted_count(a: Array<U5, u32>, b: Array<U3, u32>) -> usize {
    let zipped = a.into_fixed_iter().zip(b.into_fixed_iter()); // min(5, 3) = 3
    zipped.take(U2::default()).count().value()
        + a.into_fixed_iter().skip(U2::default()).count().value()
}

#[test]
fn counts_are_constants() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        chained_count,
        adapted_count
    );
}

// ---------------------------------------------------------------------------
// Pipelines over static arrays
// ---------------------------------------------------------------------------

/// Pairwise sums through `zip_exact`, `map` and `collect`.
fn add_pairs(a: Array<U4, u32>, b: Array<U4, u32>) -> Array<U4, u32> {
    a.into_fixed_iter()
        .zip_exact(b.into_fixed_iter())
        .map(|(x, y)| x.wrapping_add(y))
        .collect()
}

/// The same, by hand, over plain arrays.
fn add_pairs_by_hand(a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
    [
        a[0].wrapping_add(b[0]),
        a[1].wrapping_add(b[1]),
        a[2].wrapping_add(b[2]),
        a[3].wrapping_add(b[3]),
    ]
}

/// Joining two arrays and reversing: `chain` and `rev`, from both ends.
fn reverse_join(a: Array<U2, u32>, b: Array<U3, u32>) -> Array<U5, u32> {
    a.into_fixed_iter()
        .chain(b.into_fixed_iter())
        .rev()
        .collect()
}

/// Weighting each element by its index.
fn weighted(a: Array<U4, u32>) -> Array<U4, u32> {
    a.into_fixed_iter()
        .enumerate()
        .map(|(i, x)| x.wrapping_mul(i as u32))
        .collect()
}

/// Splitting pairs into two arrays.
fn split_pairs(a: Array<U3, (u32, u32)>) -> (Array<U3, u32>, Array<U3, u32>) {
    a.into_fixed_iter().collect_unzip()
}

/// The same pairwise sums, through references.
fn add_pairs_by_ref(a: &Array<U4, u32>, b: &Array<U4, u32>) -> Array<U4, u32> {
    a.fixed_iter()
        .zip_exact(b.fixed_iter())
        .map(|(x, y)| x.wrapping_add(*y))
        .collect()
}

/// A `for` loop over a fixed iterator.
fn sum_by_loop(a: &Array<U4, u32>) -> u32 {
    let mut sum = 0u32;
    for x in a.fixed_iter() {
        sum = sum.wrapping_add(*x);
    }
    sum
}

/// Weighting by position through `range`, padding with `once`, and a fill
/// with `repeat`.
fn sources(a: Array<U3, u32>) -> Array<U5, u32> {
    range(U0::default(), U3::default())
        .zip_exact(a.into_fixed_iter())
        .map(|(i, x)| x.wrapping_mul(i as u32))
        .chain(once(7))
        .chain(repeat(1, U1::default()))
        .collect()
}

/// Flattening rows into one array.
fn flat(rows: Array<U2, Array<U2, u32>>) -> Array<U4, u32> {
    rows.into_fixed_iter().flatten().collect()
}

#[test]
fn a_static_pipeline_is_as_cheap_as_code_by_hand() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        add_pairs_by_hand,
        add_pairs,
        reverse_join,
        weighted,
        add_pairs_by_ref,
        sum_by_loop,
        split_pairs,
        sources,
        flat
    );
}

// ---------------------------------------------------------------------------
// Counts of run-time lengths, with the label context as a type parameter
// ---------------------------------------------------------------------------
//
// `ir-assert` compiles each function at types it can name, so the functions
// below are generic over the context of their labels, and name the labels
// through the crate's hidden paths. Code outside a test like this one never
// names them: the test at the end makes the labels with `entype!`.

/// The context the generic functions below are compiled at: the one the body
/// of a `#[entype]` function with the root key has.
type Grid = Ctx<'static, RootKey>;

type Rows<Cx> = Dynamic<Cx, U0>;
type Cols<Cx> = Dynamic<Cx, U1>;

/// A count through `zip_exact`, `map`, `rev` and `enumerate` is the array's
/// stored length: one load.
fn zipped_count<Cx: Context>(a: &Array<Rows<Cx>, u32>, b: &Array<Rows<Cx>, u32>) -> usize {
    a.fixed_iter()
        .zip_exact(b.fixed_iter())
        .map(|(x, y)| x.wrapping_add(*y))
        .rev()
        .enumerate()
        .count()
        .value()
}

/// `take(rows)` from `rows + cols` items: the count is `rows` by type, and its
/// value is the smaller of two loads.
fn taken_count<Cx: Context>(a: &Array<Sum<Rows<Cx>, Cols<Cx>>, u32>, rows: Rows<Cx>) -> usize {
    a.fixed_iter().take(rows).count().value()
}

/// `skip(rows)` from `rows + cols` items: the count is `cols` by type, with no
/// check at run time.
fn skipped_count<Cx: Context>(a: &Array<Sum<Rows<Cx>, Cols<Cx>>, u32>, rows: Rows<Cx>) -> usize {
    a.fixed_iter().skip(rows).count().value()
}

#[test]
fn counts_of_run_time_lengths_need_no_checks() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        zipped_count::<Grid>,
        taken_count::<Grid>,
        skipped_count::<Grid>
    );
}

// ---------------------------------------------------------------------------
// Casts after `if_equal`
// ---------------------------------------------------------------------------

/// The proof that `Cols` holds the value of `Rows`.
type ColsAreRows<'w, Cx> = Rewrite<'w, Cols<Cx>, Rows<Cx>>;

/// `rows + cols`, with `cols` replaced by `rows`.
type TwiceRows<Cx> = Subst<Sum<Rows<Cx>, Cols<Cx>>, Cols<Cx>, Rows<Cx>>;

/// A number keeps its value.
fn cast_number<Cx: Context>(rw: ColsAreRows<'_, Cx>, n: Sum<Rows<Cx>, Cols<Cx>>) -> TwiceRows<Cx> {
    rw.number(n)
}

/// After the cast, `zip_exact` takes the two lengths with no check, and the
/// count is one load.
fn cast_count<Cx: Context>(
    rw: ColsAreRows<'_, Cx>,
    a: &Array<Cols<Cx>, u32>,
    b: &Array<Rows<Cx>, u32>,
) -> usize {
    rw.fixed_iter(a.fixed_iter())
        .zip_exact(b.fixed_iter())
        .count()
        .value()
}

/// A run-time length to another: the elements stay where they are.
fn cast_array<Cx: Context>(
    rw: ColsAreRows<'_, Cx>,
    a: Array<Cols<Cx>, u64>,
) -> Array<Rows<Cx>, u64> {
    rw.array(a)
}

/// `rows + cols` to `2 * rows`.
fn cast_sum_array<Cx: Context>(
    rw: ColsAreRows<'_, Cx>,
    a: Array<Sum<Rows<Cx>, Cols<Cx>>, u64>,
) -> Array<TwiceRows<Cx>, u64> {
    rw.array(a)
}

/// A static length has no label to replace: the array is only moved.
fn cast_static_array<Cx: Context>(rw: ColsAreRows<'_, Cx>, a: Array<U8, u64>) -> Array<U8, u64> {
    rw.array(a)
}

/// `rows` by `cols` to `rows` by `rows`.
fn cast_matrix<Cx: Context>(
    rw: ColsAreRows<'_, Cx>,
    m: Matrix<Rows<Cx>, Cols<Cx>, u64>,
) -> Matrix<Rows<Cx>, Rows<Cx>, u64> {
    rw.matrix(m)
}

/// A static shape: the matrix is only moved.
fn cast_static_matrix<Cx: Context>(
    rw: ColsAreRows<'_, Cx>,
    m: Matrix<U2, U3, u64>,
) -> Matrix<U2, U3, u64> {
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
        cast_number::<Grid>,
        cast_count::<Grid>,
        cast_array::<Grid>,
        cast_sum_array::<Grid>,
        cast_static_array::<Grid>,
        cast_matrix::<Grid>,
        cast_static_matrix::<Grid>
    );
}

// ---------------------------------------------------------------------------
// Indexing and counting by a proof
// ---------------------------------------------------------------------------

/// A static index below a static length: a load, with no bounds check.
fn index_static(a: &Array<U8, u64>) -> u64 {
    a[U3::default()]
}

/// An index proven below the length at run time: a load, with no bounds check.
fn index_by_proof<Cx: Context>(
    a: &Array<Rows<Cx>, u64>,
    p: InRange<U0, Cols<Cx>, Rows<Cx>>,
) -> u64 {
    a[p]
}

/// An index that `position` found.
fn index_by_position<Cx: Context>(
    a: &Array<Rows<Cx>, u64>,
    p: InRange<U0, usize, Rows<Cx>>,
) -> u64 {
    a[p]
}

/// `take` with a proof `cols <= rows` checked at run time: the count needs no
/// check.
fn taken_by_proof<Cx: Context>(
    a: &Array<Rows<Cx>, u32>,
    p: InRange<U0, Cols<Cx>, Inc<Rows<Cx>>>,
) -> usize {
    a.fixed_iter().take(p).count().value()
}

/// `rows + cols + 1`.
type PastBoth<Cx> = Inc<Sum<Rows<Cx>, Cols<Cx>>>;

/// A context with a larger key than `Grid`'s: that of a block inside it.
type Higher = Ctx<'static, After<RootKey>>;

/// `rows + k + 1`, with `k` a label of the higher context `Hx`.
type PastInner<Cx, Hx> = Inc<Sum<Rows<Cx>, Dynamic<Hx, U0>>>;

/// Indexing an array of a higher context's length by a lower number: `rows <
/// rows + k + 1` by the types, across the two contexts, so there is no check.
/// The keys are fixed, since a generic key has no known order against
/// another one. `_k` only names the higher context for the caller.
fn index_nested<Cx, Hx>(
    a: &Array<PastInner<Cx, Hx>, u64>,
    rows: Rows<Cx>,
    _k: Dynamic<Hx, U0>,
) -> u64
where
    Cx: Context<Key = RootKey>,
    Hx: Context<Key = After<RootKey>>,
{
    a[rows]
}

/// `skip` by an `InRange` the types show, `rows < rows + cols + 1`: the count,
/// `cols + 1`, needs no check.
fn skipped_by_types<Cx: Context>(a: &Array<PastBoth<Cx>, u32>, rows: Rows<Cx>) -> usize {
    let p = InRange::by_types(Z, rows, a.dim());
    a.fixed_iter().skip(p).count().value()
}

/// A loop over `indices`: each index is a proof, so reading two arrays of
/// the same run-time length needs no bounds check.
fn dot_by_indices<Cx: Context>(a: &Array<Rows<Cx>, u32>, b: &Array<Rows<Cx>, u32>) -> u32 {
    let mut sum = 0u32;
    for i in indices(a.dim()) {
        sum = sum.wrapping_add(a[i].wrapping_mul(b[i]));
    }
    sum
}

#[test]
fn a_loop_over_indices_cannot_panic() {
    // A loop has branches; what matters is that no bounds check is left.
    assert_ir!(no_panic & calls.len().eq(0), dot_by_indices::<Grid>);
}

/// `From<[T; N]>`: the lengths are checked when built, so the run-time
/// fallback for a short array is gone.
fn from_rust_array(x: [u32; 4]) -> Array<U4, u32> {
    x.into()
}

/// `Matrix::new`: the nested Rust array moves in as it is.
fn matrix_from_rust_arrays(x: [[u32; 3]; 2]) -> Matrix<U2, U3, u32> {
    Matrix::new(x)
}

#[test]
fn from_a_rust_array_cannot_panic() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        from_rust_array,
        matrix_from_rust_arrays
    );
    assert_eq!(*from_rust_array([1, 2, 3, 4]), [1, 2, 3, 4]);
    let m = matrix_from_rust_arrays([[1, 2, 3], [4, 5, 6]]);
    assert_eq!((m[(U0, U2)], m[(U1, U0)]), (3, 4));
}

#[test]
fn indexing_and_counting_by_a_proof_need_no_check() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        index_static,
        index_by_proof::<Grid>,
        index_by_position::<Grid>,
        taken_by_proof::<Grid>,
        skipped_by_types::<Grid>,
        index_nested::<Grid, Higher>
    );
}

// ---------------------------------------------------------------------------
// Iterating and indexing with no check at run time
// ---------------------------------------------------------------------------

/// A loop over an array of run-time length. The iterator steps a pointer and
/// never compares it with the end: only the loop's count stops it.
fn sum_by_fixed_iter<Cx: Context>(a: &Array<Rows<Cx>, u32>) -> u32 {
    let mut sum = 0u32;
    for x in a.fixed_iter() {
        sum = sum.wrapping_add(*x);
    }
    sum
}

/// Every element of a borrow of run-time length, doubled in place through the
/// `&mut View` given by value: no check either.
fn double_through_a_view<Cx: Context>(r: &mut View<Rows<Cx>, u32>) {
    for x in r.into_fixed_iter() {
        *x = x.wrapping_mul(2);
    }
}

/// Two arrays zipped and moved out, element by element. (A run-time length
/// would free its box, a call `ir-assert` cannot look into.)
fn sum_moved_out(a: Array<U4, u32>, b: Array<U4, u32>) -> u32 {
    let mut sum = 0u32;
    for (x, y) in a.into_fixed_iter().zip_exact(b.into_fixed_iter()) {
        sum = sum.wrapping_add(x.wrapping_mul(y));
    }
    sum
}

/// A write through a `&mut View` by a static index: one store.
fn write_a_view(r: &mut View<U8, u64>) {
    r[U3] = 7;
}

/// A read through a `&View` by a proof: one load.
fn view_by_proof<Cx: Context>(r: &View<Rows<Cx>, u64>, p: InRange<U0, Cols<Cx>, Rows<Cx>>) -> u64 {
    r[p]
}

/// `split_at` by a number the types show is at most the length, then a read
/// of the tail by a proof: only pointer arithmetic and a load.
fn split_then_index<Cx: Context>(
    r: &View<Sum<Rows<Cx>, Cols<Cx>>, u64>,
    rows: Rows<Cx>,
    p: InRange<U0, usize, Cols<Cx>>,
) -> u64 {
    let (_, tail) = r.split_at(rows);
    tail[p]
}

/// A part by `span`, then an element of it: one load.
fn span_then_index(r: &View<U8, u64>) -> u64 {
    r.get(span(U2, U5))[U1]
}

/// A part by `[]`, of an array of run-time length `rows + cols`, then an
/// element of it: one load.
fn index_a_part_of_a_run_time_length<Cx: Context>(
    a: &Array<Sum<Rows<Cx>, Cols<Cx>>, u64>,
    rows: Rows<Cx>,
    p: InRange<U0, usize, Cols<Cx>>,
) -> u64 {
    a[rows..][p]
}

/// `first` and `last` of a view: the types prove it is not empty, so two
/// loads.
fn view_first_and_last(r: &View<U8, u64>) -> u64 {
    r.first().wrapping_add(*r.last())
}

/// `last` of an array of run-time length `rows + 1`: one load, with no
/// bounds check.
fn last_of_a_run_time_length<Cx: Context>(a: &Array<Inc<Rows<Cx>>, u64>) -> u64 {
    *a.last()
}

/// A matrix read by static numbers: two loads.
fn matrix_at(m: &Matrix<U2, U3, u32>) -> u32 {
    m.at(U1, U2).wrapping_add(m[(U0, U1)])
}

/// A matrix of run-time shape read by proofs: a multiply, an add and a load.
fn matrix_by_proofs<Cx: Context>(
    m: &Matrix<Rows<Cx>, Cols<Cx>, u32>,
    row: InRange<U0, usize, Rows<Cx>>,
    column: InRange<U0, usize, Cols<Cx>>,
) -> u32 {
    m[(row, column)]
}

/// `dot` of static shapes: the types prove the inner sizes equal, and the
/// loops read the cells with no check.
fn matrix_dot(a: &Matrix<U2, U3, u32>, b: &Matrix<U3, U2, u32>) -> Matrix<U2, U2, u32> {
    a.dot(b)
}

#[test]
fn loops_over_run_time_lengths_check_no_index() {
    // A loop has branches; what matters is that no check is left.
    assert_ir!(
        no_panic & calls.len().eq(0),
        sum_by_fixed_iter::<Grid>,
        double_through_a_view::<Grid>,
        matrix_dot
    );
}

#[test]
fn views_and_matrix_indexing_check_nothing() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        sum_moved_out,
        write_a_view,
        span_then_index,
        index_a_part_of_a_run_time_length::<Grid>,
        view_first_and_last,
        last_of_a_run_time_length::<Grid>,
        view_by_proof::<Grid>,
        split_then_index::<Grid>,
        matrix_at,
        matrix_by_proofs::<Grid>
    );
}

#[test]
#[entype]
fn the_unchecked_functions_compute_what_they_claim() {
    let n = entype!({ 4 });
    let m = entype!({ 2 });
    let mut a: Array<_, u32> = range(Z, n).map(|i| i as u32 + 1).collect();
    assert_eq!(sum_by_fixed_iter(&a), 10);
    double_through_a_view(&mut a);
    assert_eq!(*a, [2, 4, 6, 8]);
    let (x, y): (Array<U4, u32>, Array<U4, u32>) = ([1, 2, 3, 4].into(), [10, 20, 30, 40].into());
    assert_eq!(sum_moved_out(x, y), 10 + 40 + 90 + 160);

    let mut c: Array<U8, u64> = range(Z, U8).map(|i| i as u64).collect();
    write_a_view(&mut c);
    assert_eq!(c[U3], 7);
    assert_eq!(span_then_index(&c), 7);
    assert_eq!(view_first_and_last(&c), 7);
    let f: Array<_, u64> = range(Z, n + U1).map(|i| i as u64 * 2).collect();
    assert_eq!(last_of_a_run_time_length(&f), 8);

    let d: Array<_, u64> = range(Z, n).map(|i| i as u64 * 100).collect();
    let p = m.below(n).unwrap();
    assert_eq!(view_by_proof(&d, p), 200);

    let e: Array<_, u64> = range(Z, n + m).map(|i| i as u64).collect();
    let q = 1.below(m).unwrap();
    assert_eq!(split_then_index(&e, n, q), 5);
    assert_eq!(index_a_part_of_a_run_time_length(&e, n, q), 5);

    let s: Matrix<U2, U3, u32> = Matrix::new([[1, 2, 3], [4, 5, 6]]);
    assert_eq!(matrix_at(&s), 6 + 2);
    let t: Matrix<U3, U2, u32> = Matrix::new([[1, 0], [0, 1], [1, 1]]);
    assert_eq!(matrix_dot(&s, &t), Matrix::new([[4, 5], [10, 11]]));

    let g = Matrix::from_fn_with(n, m, |r, c| (r * 10 + c) as u32);
    let (row, column) = (3.below(n).unwrap(), 1.below(m).unwrap());
    assert_eq!(matrix_by_proofs(&g, row, column), 31);
}

// ---------------------------------------------------------------------------
// Parts, splits and iteration of views
// ---------------------------------------------------------------------------

/// Each kind of part of a static array, then an element of it: loads.
fn parts_of_a_static_array(a: &Array<U8, u64>) -> u64 {
    a[..U3][U1]
        .wrapping_add(a[..=U3][U3])
        .wrapping_add(a[U2..][U0])
        .wrapping_add(a[..][U7])
}

/// `..rows` of a view of run-time length `rows + cols`, then an element of it.
fn part_up_to_a_label<Cx: Context>(
    r: &View<Sum<Rows<Cx>, Cols<Cx>>, u64>,
    rows: Rows<Cx>,
    p: InRange<U0, usize, Rows<Cx>>,
) -> u64 {
    r.get(..rows)[p]
}

/// `..=p`, with `p` a proof that `cols < rows`: a part of length `cols + 1`.
fn part_through_a_proof<Cx: Context>(
    r: &View<Rows<Cx>, u64>,
    p: InRange<U0, Cols<Cx>, Rows<Cx>>,
    q: InRange<U0, usize, Inc<Cols<Cx>>>,
) -> u64 {
    r.get(..=p)[q]
}

/// `span(rows, end)`, with `end` of type `rows + cols`: a part of length
/// `cols`. (Adding `rows + cols` here would check for overflow.)
fn span_of_labels<Cx: Context>(
    r: &View<Sum<Rows<Cx>, Cols<Cx>>, u64>,
    rows: Rows<Cx>,
    end: Sum<Rows<Cx>, Cols<Cx>>,
    p: InRange<U0, usize, Cols<Cx>>,
) -> u64 {
    r.get(span(rows, end))[p]
}

/// `split_at_mut`, then a write to each part: two stores.
fn split_mut_then_write<Cx: Context>(
    r: &mut View<Sum<Rows<Cx>, Cols<Cx>>, u64>,
    rows: Rows<Cx>,
    p: InRange<U0, usize, Rows<Cx>>,
    q: InRange<U0, usize, Cols<Cx>>,
) {
    let (head, tail) = r.split_at_mut(rows);
    head[p] = 1;
    tail[q] = 2;
}

/// `swap` by static numbers: two loads and two stores.
fn swap_by_numbers(r: &mut View<U8, u64>) {
    r.swap(U1, U6);
}

/// `swap` by proofs checked at run time: no check again.
fn swap_by_proofs<Cx: Context>(
    r: &mut View<Rows<Cx>, u64>,
    p: InRange<U0, usize, Rows<Cx>>,
    q: InRange<U0, Cols<Cx>, Rows<Cx>>,
) {
    r.swap(p, q);
}

#[test]
fn parts_and_splits_check_nothing() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        parts_of_a_static_array,
        part_up_to_a_label::<Grid>,
        part_through_a_proof::<Grid>,
        span_of_labels::<Grid>,
        split_mut_then_write::<Grid>,
        swap_by_numbers,
        swap_by_proofs::<Grid>
    );
}

#[test]
#[entype]
fn parts_and_splits_give_what_they_claim() {
    let n = entype!({ 4 });
    let m = entype!({ 2 });
    let a: Array<U8, u64> = range(Z, U8).map(|i| i as u64).collect();
    assert_eq!(parts_of_a_static_array(&a), 1 + 3 + 2 + 7);

    let mut b: Array<_, u64> = range(Z, n + m).map(|i| i as u64 * 10).collect();
    assert_eq!(part_up_to_a_label(&b, n, 3.below(n).unwrap()), 30);
    assert_eq!(span_of_labels(&b, n, n + m, 1.below(m).unwrap()), 50);
    split_mut_then_write(&mut b, n, 0.below(n).unwrap(), 1.below(m).unwrap());
    assert_eq!(*b.as_slice(), [1, 10, 20, 30, 40, 2]);

    let c: Array<_, u64> = range(Z, n).map(|i| i as u64).collect();
    let q = 2.below(m + U1).unwrap();
    assert_eq!(part_through_a_proof(&c, m.below(n).unwrap(), q), 2);

    let mut d: Array<U8, u64> = range(Z, U8).map(|i| i as u64).collect();
    swap_by_numbers(&mut d);
    assert_eq!((d[U1], d[U6]), (6, 1));
    let mut e: Array<_, u64> = range(Z, n).map(|i| i as u64).collect();
    swap_by_proofs(&mut e, 0.below(n).unwrap(), m.below(n).unwrap());
    assert_eq!(*e, [2, 1, 0, 3]);
}

/// One step of the iterator of a `&View`, as a `dyn Iterator` calls it: not
/// inlined into a loop. The end check compares with the length, a constant
/// here.
fn next_of_a_static_view<'a>(it: &mut Iter<'a, U8, u64>) -> Option<&'a u64> {
    it.next()
}

/// The same from the back, for a run-time length.
fn next_back_of_a_run_time_length<'a, Cx: Context>(
    it: &mut Iter<'a, Rows<Cx>, u64>,
) -> Option<&'a u64> {
    it.next_back()
}

#[test]
fn a_step_of_a_view_iterator_cannot_panic() {
    assert_ir!(
        no_panic & calls.len().eq(0) & allocas.len().eq(0),
        next_of_a_static_view,
        next_back_of_a_run_time_length::<Grid>
    );
}

// ---------------------------------------------------------------------------
// Rust arrays and pairs as fixed iterators
// ---------------------------------------------------------------------------

/// A Rust array moved out: it becomes an `Array` by a cast, and the loop over
/// its static length unrolls.
fn sum_of_a_rust_array(a: [u32; 8]) -> u32 {
    Counted::new(a.into_fixed_iter()).fold(0u32, |s, x| s.wrapping_add(x))
}

/// The same, by reference.
fn sum_of_a_borrowed_rust_array(a: &[u32; 8]) -> u32 {
    Counted::new(a.into_fixed_iter()).fold(0u32, |s, x| s.wrapping_add(*x))
}

/// The same, by mutable reference.
fn double_a_rust_array(a: &mut [u32; 8]) {
    for x in Counted::new(a.into_fixed_iter()) {
        *x = x.wrapping_mul(2);
    }
}

/// A pair of Rust arrays, one after the other, into an `Array` of the sum of
/// their lengths.
fn join_two_rust_arrays(a: [u32; 3], b: [u32; 5]) -> Array<U8, u32> {
    (a, b).into_fixed_iter().collect()
}

/// A static `Array` into a Rust array of its length: the elements move as
/// they are.
fn into_a_rust_array(a: Array<U4, u32>) -> Result<[u32; 4], Box<[u32]>> {
    a.into_std()
}

/// A static view borrowed as a Rust array, shared and mutably: the same
/// pointer.
fn as_a_rust_array(r: &View<U4, u32>) -> Result<&[u32; 4], &[u32]> {
    r.as_std()
}

fn as_a_mutable_rust_array(r: &mut View<U4, u32>) -> Result<&mut [u32; 4], &mut [u32]> {
    r.as_std_mut()
}

/// A labeled `Array` gives its boxed slice as it is: no check of its length,
/// and no call to free or copy the box.
fn into_the_boxed_slice<Cx: Context>(a: Array<Rows<Cx>, u32>) -> Result<[u32; 4], Box<[u32]>> {
    a.into_std()
}

/// A labeled view gives its slice: no check either.
fn as_the_slice<Cx: Context>(r: &View<Rows<Cx>, u32>) -> Result<&[u32; 4], &[u32]> {
    r.as_std()
}

#[test]
fn to_std_costs_nothing() {
    assert_ir!(
        no_panic & calls.len().eq(0) & branches.len().eq(0) & basic_blocks.len().eq(1),
        into_a_rust_array,
        as_a_rust_array,
        as_a_mutable_rust_array,
        into_the_boxed_slice::<Grid>,
        as_the_slice::<Grid>
    );
    let mut a: Array<U4, u32> = [1, 2, 3, 4].into();
    assert_eq!(into_a_rust_array(a), Ok([1, 2, 3, 4]));
    assert_eq!(as_a_rust_array(&a), Ok(&[1, 2, 3, 4]));
    assert_eq!(as_a_mutable_rust_array(&mut a), Ok(&mut [1, 2, 3, 4]));
}

#[test]
fn rust_arrays_and_pairs_cost_nothing() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        sum_of_a_rust_array,
        sum_of_a_borrowed_rust_array,
        double_a_rust_array,
        join_two_rust_arrays
    );
    assert_eq!(sum_of_a_rust_array([1, 2, 3, 4, 5, 6, 7, 8]), 36);
    assert_eq!(sum_of_a_borrowed_rust_array(&[1; 8]), 8);
    let mut a = [1, 2, 3, 4, 5, 6, 7, 8];
    double_a_rust_array(&mut a);
    assert_eq!(a, [2, 4, 6, 8, 10, 12, 14, 16]);
    assert_eq!(
        *join_two_rust_arrays([1, 2, 3], [4, 5, 6, 7, 8]),
        [1, 2, 3, 4, 5, 6, 7, 8]
    );
}

// ---------------------------------------------------------------------------
// `for` loops over `&Array` and `&mut Array` of a static length
// ---------------------------------------------------------------------------

/// A `for` loop over `&Array<U0, _>`: no element, so no loop at all.
fn sum_by_ref_u0(a: &Array<U0, u32>) -> u32 {
    let mut sum = 0u32;
    for x in a {
        sum = sum.wrapping_add(*x);
    }
    sum
}

/// A `for` loop over `&Array<U1, _>`: one load, no loop.
fn sum_by_ref_u1(a: &Array<U1, u32>) -> u32 {
    let mut sum = 0u32;
    for x in a {
        sum = sum.wrapping_add(*x);
    }
    sum
}

/// A `for` loop over `&mut Array<U0, _>`.
fn double_by_mut_u0(a: &mut Array<U0, u32>) {
    for x in a {
        *x = x.wrapping_mul(2);
    }
}

/// A `for` loop over `&mut Array<U1, _>`: one load and one store.
fn double_by_mut_u1(a: &mut Array<U1, u32>) {
    for x in a {
        *x = x.wrapping_mul(2);
    }
}

/// The same loops at `U8`, `D0<D1<Z>>`, unrolled when the length is known.
fn sum_by_ref_u8(a: &Array<U8, u32>) -> u32 {
    let mut sum = 0u32;
    for x in a {
        sum = sum.wrapping_add(*x);
    }
    sum
}

fn double_by_mut_u8(a: &mut Array<U8, u32>) {
    for x in a {
        *x = x.wrapping_mul(2);
    }
}

/// A `for` loop over an `Array` by value: the elements move out, and the loop
/// unrolls as for `&Array`.
fn sum_by_value_u8(a: Array<U8, u32>) -> u32 {
    let mut sum = 0u32;
    for x in a {
        sum = sum.wrapping_add(x);
    }
    sum
}

#[test]
fn a_loop_over_a_short_static_array_is_one_block() {
    assert_ir!(
        no_panic
            & calls.len().eq(0)
            & branches.len().eq(0)
            & basic_blocks.len().eq(1)
            & allocas.len().eq(0),
        sum_by_ref_u0,
        sum_by_ref_u1,
        double_by_mut_u0,
        double_by_mut_u1,
        sum_by_ref_u8,
        double_by_mut_u8,
        sum_by_value_u8
    );
    let mut one: Array<U1, u32> = [7].into();
    assert_eq!(sum_by_ref_u1(&one), 7);
    double_by_mut_u1(&mut one);
    assert_eq!(one[U0], 14);
    let mut eight: Array<U8, u32> = range(Z, U8).map(|i| i as u32).collect();
    assert_eq!(sum_by_ref_u8(&eight), 28);
    assert_eq!(sum_by_value_u8(eight), 28);
    double_by_mut_u8(&mut eight);
    assert_eq!(*eight, [0, 2, 4, 6, 8, 10, 12, 14]);
    let mut none: Array<U0, u32> = [].into();
    assert_eq!(sum_by_ref_u0(&none), 0);
    double_by_mut_u0(&mut none);
}

// ---------------------------------------------------------------------------
// Building arrays and matrices out of others
// ---------------------------------------------------------------------------
//
// At these lengths the steps are not all inlined, so a check left inside one
// would show.

/// `push`: the item from `once` is taken with no check.
fn push_to_31(a: Array<U31, u32>) -> Array<U32, u32> {
    a.push(99)
}

/// `pop`: the items are moved out by the count, with no check.
fn pop_from_32(a: Array<U32, u32>) -> (Array<U31, u32>, u32) {
    a.pop()
}

/// `split_at`: likewise.
fn split_32(a: Array<U32, u32>) -> (Array<U16, u32>, Array<U16, u32>) {
    a.into_split_at(U16)
}

/// `from_diag`: the row and column of each cell come from a division with no
/// check for zero.
fn diag_8(d: Array<U8, u32>) -> Matrix<U8, U8, u32> {
    Matrix::from_diag(U8::default(), U8::default(), d)
}

/// `kron`: likewise.
fn kron_3(a: &Matrix<U3, U3, u32>, b: &Matrix<U3, U3, u32>) -> Matrix<U9, U9, u32> {
    a.kron(b)
}

#[test]
fn building_out_of_others_cannot_panic() {
    assert_ir!(
        no_panic & calls.len().eq(0) & branches.len().eq(0),
        push_to_31,
        pop_from_32,
        split_32
    );
    // The builder of the storage may be left a call here; it cannot panic.
    assert_ir!(no_panic, diag_8, kron_3);

    let a: Array<U32, u32> = range(Z, U32).map(|i| i as u32).collect();
    let (rest, last) = pop_from_32(a);
    assert_eq!((rest[U30], last), (30, 31));
    assert_eq!((push_to_31(rest)[U31], push_to_31(rest)[U30]), (99, 30));
    let (head, tail) = split_32(a);
    assert_eq!((head[U15], tail[U0]), (15, 16));
    let d = diag_8(range(Z, U8).map(|i| i as u32 + 1).collect());
    assert_eq!((d[(U7, U7)], d[(U7, U6)]), (8, 0));
    let m: Matrix<U3, U3, u32> = range(Z, U9).map(|i| i as u32).collect();
    let k = kron_3(&m, &m);
    assert_eq!(k[(U8, U8)], 8 * 8);
    assert_eq!(k[(U4, U5)], m[(U1, U1)] * m[(U1, U2)]);
}

// ---------------------------------------------------------------------------
// And they compute what they claim
// ---------------------------------------------------------------------------

#[test]
#[entype]
fn the_functions_compute_what_they_claim() {
    let a: Array<U4, u32> = range(Z, <U4>::default()).map(|i| i as u32 + 1).collect();
    let b: Array<U4, u32> = range(Z, <U4>::default())
        .map(|i| 10 * (i as u32 + 1))
        .collect();
    let by_hand = add_pairs_by_hand([1, 2, 3, 4], [10, 20, 30, 40]);
    assert_eq!(add_pairs(a, b).iter().copied().collect::<Vec<_>>(), by_hand);
    assert_eq!(
        add_pairs_by_ref(&a, &b).iter().copied().collect::<Vec<_>>(),
        by_hand
    );
    assert_eq!(
        weighted(a).iter().copied().collect::<Vec<_>>(),
        [0, 2, 6, 12]
    );
    assert_eq!(sum_by_loop(&a), 10);

    let two: Array<U2, u32> = range(Z, <U2>::default()).map(|i| i as u32).collect();
    let three: Array<U3, u32> = range(Z, <U3>::default()).map(|i| i as u32 + 5).collect();
    assert_eq!(
        reverse_join(two, three).iter().copied().collect::<Vec<_>>(),
        [7, 6, 5, 1, 0]
    );

    let three: Array<U3, u32> = range(Z, <U3>::default()).map(|i| i as u32 + 1).collect();
    assert_eq!(
        sources(three).iter().copied().collect::<Vec<_>>(),
        [0, 2, 6, 7, 1]
    );
    let rows: Array<U2, Array<U2, u32>> = range(Z, <U2>::default())
        .map(|r| {
            range(Z, U2::default())
                .map(|c| (r * 2 + c) as u32)
                .collect()
        })
        .collect();
    assert_eq!(flat(rows).iter().copied().collect::<Vec<_>>(), [0, 1, 2, 3]);

    let pairs: Array<U3, (u32, u32)> = range(Z, <U3>::default())
        .map(|i| (i as u32, 10 * i as u32))
        .collect();
    let (firsts, seconds) = split_pairs(pairs);
    assert_eq!(firsts.iter().copied().collect::<Vec<_>>(), [0, 1, 2]);
    assert_eq!(seconds.iter().copied().collect::<Vec<_>>(), [0, 10, 20]);

    {
        let rows = entype!({ 2 });
        let cols = entype!({ 3 });
        let a = range(Z, rows).map(|i| i as u32).collect();
        let b = range(Z, rows).map(|i| i as u32).collect();
        let both = range(Z, rows.nat_add(cols)).map(|i| i as u32).collect();
        assert_eq!(zipped_count(&a, &b), 2);
        assert_eq!(taken_count(&both, rows), 2);
        assert_eq!(skipped_count(&both, rows), 3);
    };

    {
        let rows = entype!({ 2 });
        let cols = entype!({ 2 });
        let x: Array<_, u32> = range(Z, cols).map(|i| i as u32).collect();
        let y: Array<_, u32> = range(Z, rows).map(|i| i as u32).collect();
        let c: Array<_, u64> = range(Z, cols).map(|i| i as u64).collect();
        let both: Array<_, u64> = range(Z, rows.nat_add(cols)).map(|i| i as u64).collect();
        let fixed: Array<U8, u64> = range(Z, U8::default()).map(|i| i as u64).collect();
        let m = Matrix::from_fn_with(rows, cols, |r, c| (r * 2 + c) as u64);
        let fixed_m = Matrix::from_fn_with(U2::default(), U3::default(), |r, c| (r * 3 + c) as u64);
        let at = c.as_ptr();
        if_equal(rows, cols, |rw| {
            assert_eq!(cast_number(rw, rows.nat_add(cols)).value(), 4);
            assert_eq!(cast_count(rw, &x, &y), 2);
            let c = cast_array(rw, c);
            assert_eq!((c.as_ptr(), &**c), (at, &[0, 1][..]));
            assert_eq!(*cast_sum_array(rw, both), [0, 1, 2, 3]);
            assert_eq!(*cast_static_array(rw, fixed), [0, 1, 2, 3, 4, 5, 6, 7]);
            let m = cast_matrix(rw, m);
            let one = 1.below(m.rows()).unwrap();
            assert_eq!(*m.at(one, one), 3);
            assert_eq!(*cast_static_matrix(rw, fixed_m).at(U1, U2), 5);
        })
        .unwrap();
    };

    {
        let rows = entype!({ 3 });
        let cols = entype!({ 2 });
        let a: Array<_, u64> = range(Z, rows).map(|i| 10 + i as u64).collect();
        let b: Array<_, u32> = range(Z, rows).map(|i| i as u32).collect();
        let fixed: Array<U8, u64> = range(Z, U8::default()).map(|i| i as u64).collect();
        assert_eq!(index_static(&fixed), 3);
        assert_eq!(index_by_proof(&a, cols.below(rows).unwrap()), 12);
        let at = a.fixed_iter().position(|&x| x == 11).unwrap();
        assert_eq!(index_by_position(&a, at), 11);
        assert_eq!(taken_by_proof(&b, cols.at_most(rows).unwrap()), 2);
        let c: Array<_, u32> = range(Z, rows.nat_add(cols).nat_add(U1::default()))
            .map(|i| i as u32)
            .collect();
        assert_eq!(skipped_by_types(&c, rows), 3);
        let d: Array<_, u32> = range(Z, rows).map(|i| i as u32 + 1).collect();
        assert_eq!(dot_by_indices(&d, &d), 1 + 4 + 9);
    };

    // A function with no parameters has the root key, and a block inside its
    // body the key after it.
    #[entype]
    fn nested_index() -> u64 {
        let rows = entype!({ 3 });
        {
            let k = entype!({ 2 });
            let e: Array<_, u64> = range(Z, rows.nat_add(k).inc()).map(|i| i as u64).collect();
            index_nested(&e, rows, k)
        }
    }
    assert_eq!(nested_index(), 3);

    assert_eq!(
        chained_count(
            range(Z, U3::default()).map(|_| 0).collect(),
            range(Z, U4::default()).map(|_| 0).collect()
        ),
        7
    );
    assert_eq!(
        adapted_count(
            range(Z, U5::default()).map(|_| 0).collect(),
            range(Z, U3::default()).map(|_| 0).collect()
        ),
        2 + 3
    );
}
