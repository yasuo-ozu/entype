//! Matrices whose shapes are computed rather than checked.
#![cfg(all(feature = "alloc", feature = "macros"))]

use core::convert::Infallible;
use entype::algebra::*;
use entype::array::*;
use entype::entype;
use entype::matrix::*;
use entype::nat::*;
use entype::proof::{InRange, Side, UsizeBounds};

fn same_type<T>(_: T, _: T) {}

/// A proof that `i` is below `bound`, to index a matrix of a labeled size.
fn ix<B: Side>(i: usize, bound: B) -> InRange<U0, usize, B> {
    i.below(bound).expect("index in range")
}

#[test]
fn a_static_product_has_a_static_shape() {
    let a = Matrix::<U2, U3, i32>::from_fn_with(U2::default(), U3::default(), |r, c| {
        (r * 3 + c) as i32
    });
    let b = Matrix::<U3, U2, i32>::from_fn_with(U3::default(), U2::default(), |r, c| {
        (r * 2 + c) as i32
    });
    // Static dimensions pin the shared one, so the error type is `Infallible`.
    let p: Result<Matrix<U2, U2, i32>, Infallible> = a.dot(&b);
    let p = p.unwrap();
    // [[0,1,2],[3,4,5]] * [[0,1],[2,3],[4,5]] = [[10,13],[28,40]]
    assert_eq!(*p.at(U0, U0), 10);
    assert_eq!(*p.at(U0, U1), 13);
    assert_eq!(*p.at(U1, U0), 28);
    assert_eq!(*p.at(U1, U1), 40);
}

#[test]
fn kronecker_multiplies_both_dimensions() {
    let a = Matrix::<U2, U2, i32>::from_fn_with(U2::default(), U2::default(), |r, c| {
        [[1, 2], [3, 4]][r][c]
    });
    let b = Matrix::<U2, U2, i32>::from_fn_with(U2::default(), U2::default(), |r, c| {
        [[0, 5], [6, 7]][r][c]
    });
    let k: Matrix<U4, U4, i32> = a.kron(&b);
    // Textbook 4x4 result.
    let expected = Matrix::new([
        [0, 5, 0, 10],
        [6, 7, 12, 14],
        [0, 15, 0, 20],
        [18, 21, 24, 28],
    ]);
    assert_eq!(k, expected);
}

#[test]
#[entype]
fn a_dynamic_shape_is_carried_symbolically() {
    let rows = entype!(2);
    let cols = entype!(3);
    let m = Matrix::from_fn_with(rows, cols, |r, c| (r * 3 + c) as i32);
    assert_eq!(*m.at(ix(1, rows), ix(2, cols)), 5);
    // The shape is the pair of named numbers, not a forgotten pair of numbers.
    same_type(m.rows(), rows);
    same_type(m.cols(), cols);
}

#[test]
#[entype]
fn a_kronecker_square_keeps_its_shape() {
    // The case the whole normal form exists for: `M (x) M` has dimensions
    // `R^2` by `C^2`, and `R^2` is a number that still says what it came from.
    let rows = entype!(2);
    let cols = entype!(2);
    let m = Matrix::from_fn_with(rows, cols, |r, c| (r + c) as i32);
    let k = m.kron(&m);
    assert_eq!(k.rows().value(), 4);
    assert_eq!(k.cols().value(), 4);
    // And it is the same shape as the product of the numbers, by type.
    same_type(k.rows(), rows.nat_mul(rows));
    same_type(k.cols(), cols.nat_mul(cols));
}

#[test]
#[entype]
fn equality_compares_the_cells() {
    let rows = entype!(2);
    let cols = entype!(3);
    let wide = Matrix::from_fn_with(rows, cols, |_, _| 1);
    let same = Matrix::from_fn_with(rows, cols, |_, _| 1);
    assert_eq!(wide, same);
    assert_eq!(wide, wide.clone());

    let differing = Matrix::from_fn_with(rows, cols, |r, c| (r + c) as i32);
    assert_ne!(wide, differing);
}

#[test]
#[entype]
fn a_product_reports_a_shared_dimension_its_type_does_not_fix() {
    let rows = entype!(2);
    let cols = entype!(3);
    let four = entype!(4);
    let three = entype!(3);
    // The inner dimensions have different labels, so the types cannot
    // relate them: 3 on the left and 4 on the right. The error type says
    // so: it is a real error, not `Infallible`.
    let left = Matrix::from_fn_with(rows, cols, |r, c| (r * 3 + c) as i32);
    let right = Matrix::from_fn_with(four, rows, |r, c| (r * 2 + c) as i32);
    let err: LengthMismatch = left.dot(&right).unwrap_err();
    assert_eq!(err, LengthMismatch { left: 3, right: 4 });

    // And when the two happen to agree, it succeeds.
    let right = Matrix::from_fn_with(three, rows, |r, c| (r * 2 + c) as i32);
    assert!(left.dot(&right).is_ok());
}

#[test]
#[entype]
fn differently_named_shared_dimensions_are_checked_but_allowed() {
    // Two names the types cannot relate: the product is still expressible, and
    // the error type is a real one.
    let a = entype!(2);
    let b = entype!(3);
    let c = entype!(3);
    let d = entype!(2);
    let left = Matrix::from_fn_with(a, b, |r, c| (r * 3 + c) as i32);
    let right = Matrix::from_fn_with(c, d, |r, c| (r * 2 + c) as i32);
    let p = left.dot(&right).expect("3 == 3 at run time");
    assert_eq!(p.rows().value(), 2);
    assert_eq!(p.cols().value(), 2);
}

#[test]
#[entype]
fn a_named_shared_dimension_needs_no_check() {
    // With a name on the shared dimension the type fixes it, and the values
    // cannot disagree: one label holds one value.
    let rows = entype!(2);
    let inner = entype!(3);
    let left = Matrix::from_fn_with(rows, inner, |r, c| (r * 3 + c) as i32);
    let right = Matrix::from_fn_with(inner, rows, |r, c| (r * 2 + c) as i32);
    let p: Result<_, Infallible> = left.dot(&right);
    let p = p.unwrap();
    assert_eq!(p.rows().value(), 2);
    assert_eq!(p.cols().value(), 2);
}

#[test]
#[entype]
fn a_half_decided_shared_dimension_still_keeps_a_real_error() {
    // `ZipOutcome`'s half-decided rows. `r <= r + c` because `c` may be zero:
    // "not greater" is not "equal", so the error must stay real. If `AtMost`
    // gained `Error = Infallible`, a genuine mismatch would take the
    // uninhabited branch and fire `unreachable!()`.
    let r = entype!(2);
    let c = entype!(3);
    let one = U1::default();

    let narrow = Matrix::from_fn_with(one, r, |_, _| 1);
    let tall = Matrix::from_fn_with(r.nat_add(c), one, |_, _| 1);
    let err: LengthMismatch = narrow.dot(&tall).unwrap_err(); // AtMost
    assert_eq!(err, LengthMismatch { left: 2, right: 5 });

    let wide = Matrix::from_fn_with(one, r.nat_add(c), |_, _| 1);
    let short = Matrix::from_fn_with(r, one, |_, _| 1);
    let err: LengthMismatch = wide.dot(&short).unwrap_err(); // AtLeast
    assert_eq!(err, LengthMismatch { left: 5, right: 2 });
}

#[test]
#[entype]
fn shape_takes_rows_times_cols_items_row_by_row() {
    use entype::iter::{FixedIterator, range};

    let m = Matrix::shape(U2::default(), U3::default(), range(Z, U6::default()));
    same_type(m.rows(), U2::default());
    same_type(m.cols(), U3::default());
    assert_eq!((*m.at(U0, U2), *m.at(U1, U0)), (2, 3));

    // With labeled numbers, the count of `rows * cols` items is their product.
    let rows = entype!(2);
    let cols = entype!(3);
    let cells: Array<_, i32> = range(Z, rows * cols).map(|k| k as i32 * 10).collect();
    let m = Matrix::shape(rows, cols, cells);
    assert_eq!(
        (m[(ix(0, rows), ix(2, cols))], m[(ix(1, rows), ix(0, cols))]),
        (20, 30)
    );
}

#[test]
fn zeros_ones_and_eye() {
    let z: Matrix<U2, U3, i32> = Matrix::zeros(U2::default(), U3::default());
    let o: Matrix<U2, U3, f64> = Matrix::ones(U2::default(), U3::default());
    let i: Matrix<U2, U3, u8> = Matrix::eye(U2::default(), U3::default());
    assert_eq!(z, Matrix::new([[0, 0, 0], [0, 0, 0]]));
    assert_eq!(o, Matrix::new([[1.0; 3]; 2]));
    assert_eq!(i, Matrix::new([[1, 0, 0], [0, 1, 0]]));
}

#[test]
fn new_takes_a_rust_array_of_rows() {
    let m: Matrix<U2, U3, i32> = Matrix::new([[1, 2, 3], [4, 5, 6]]);
    assert_eq!((*m.at(U0, U2), *m.at(U1, U0)), (3, 4));

    // The items move in: they need not be `Copy` or `Clone`.
    let s: Matrix<U1, U2, String> = Matrix::new([["a".to_string(), "b".to_string()]]);
    assert_eq!(s.at(U0, U1), "b");

    // No rows, or no columns. With no rows, `[]` does not say how long a row
    // is, so the array's type is given.
    let none: Matrix<U0, U3, i32> = Matrix::new([] as [[i32; 3]; 0]);
    assert_eq!((none.rows().value(), none.cols().value()), (0, 3));
    let empty_rows: Matrix<U2, U0, i32> = Matrix::new([[], []]);
    assert_eq!(empty_rows.rows().value(), 2);
}

#[test]
#[entype]
fn from_diag_puts_the_smaller_count_of_items_on_the_diagonal() {
    use entype::iter::{FixedIterator, range};

    // Wide and tall: 2 items either way.
    let d: Array<U2, i32> = [5, 7].into();
    let wide = Matrix::from_diag(U2::default(), U3::default(), d);
    let tall = Matrix::from_diag(U3::default(), U2::default(), d);
    assert_eq!(wide, Matrix::new([[5, 0, 0], [0, 7, 0]]));
    assert_eq!(tall, Matrix::new([[5, 0], [0, 7], [0, 0]]));

    // A labeled `n` by `n + 1` takes `n` items: the types show `n` is smaller.
    let n = entype!(3);
    let m = Matrix::from_diag(n, n.nat_add(U1::default()), range(Z, n).map(|i| i + 1));
    assert_eq!((m.rows().value(), m.cols().value()), (3, 4));
    let (r, c) = (m.rows(), m.cols());
    assert_eq!(
        (
            m[(ix(2, r), ix(2, c))],
            m[(ix(2, r), ix(3, c))],
            m[(ix(0, r), ix(1, c))]
        ),
        (3, 0, 0)
    );
}

#[test]
#[entype]
fn map_keeps_the_shape() {
    let m: Matrix<U2, U3, i32> = Matrix::new([[1, 2, 3], [4, 5, 6]]);
    let s: Matrix<U2, U3, String> = m.map(|x| x.to_string());
    assert_eq!(s.at(U1, U2), "6");

    let rows = entype!(2);
    let cols = entype!(3);
    let m = Matrix::from_fn_with(rows, cols, |r, c| r * 3 + c).map(|x| x * 10);
    same_type(m.rows(), rows);
    assert_eq!(*m.at(ix(1, rows), ix(2, cols)), 50);
}

#[test]
fn a_matrix_turns_into_a_fixed_iterator_row_by_row() {
    use entype::iter::{Counted, FixedIterator, IntoFixedIterator};

    let mut m: Matrix<U2, U3, i32> = Matrix::new([[1, 2, 3], [4, 5, 6]]);
    let refs: Array<U6, &i32> = (&m).into_fixed_iter().collect();
    assert_eq!(*refs, [&1, &2, &3, &4, &5, &6]);
    for x in Counted::new((&mut m).into_fixed_iter()) {
        *x *= 10;
    }
    same_type(m.clone().into_fixed_iter().count(), U6::default());
    let cells: Array<U6, i32> = m.into_fixed_iter().collect();
    assert_eq!(*cells, [10, 20, 30, 40, 50, 60]);
}

#[test]
fn collect_builds_a_matrix_of_static_dimensions() {
    use entype::iter::{FixedIterator, IntoFixedIterator, range};

    let m: Matrix<U2, U3, usize> = range(Z, U6::default()).collect();
    assert_eq!((*m.at(U0, U2), *m.at(U1, U0)), (2, 3));

    // `2 * 3` and `3 * 2` are one number, so a 2×3 collects into a 3×2.
    let t: Matrix<U3, U2, usize> = m.into_fixed_iter().collect();
    assert_eq!((*t.at(U1, U0), *t.at(U2, U1)), (2, 5));
}

#[test]
#[entype]
fn reshape_keeps_the_cells_row_by_row() {
    let m: Matrix<U2, U3, i32> = Matrix::new([[1, 2, 3], [4, 5, 6]]);
    let t: Matrix<U3, U2, i32> = m.clone().reshape(U3::default(), U2::default());
    assert_eq!((*t.at(U0, U1), *t.at(U1, U0), *t.at(U2, U1)), (2, 3, 6));
    let column: Matrix<U6, U1, i32> = m.reshape(U6::default(), U1::default());
    assert_eq!(
        (*column.at(U0, U0), *column.at(U3, U0), *column.at(U5, U0)),
        (1, 4, 6)
    );

    // With labeled numbers, `rows * cols` and `cols * rows` are one number.
    let rows = entype!(2);
    let cols = entype!(3);
    let m = Matrix::from_fn_with(rows, cols, |r, c| r * 3 + c);
    let t = m.reshape(cols, rows);
    same_type(t.rows(), cols);
    same_type(t.cols(), rows);
    let (r, c) = (t.rows(), t.cols());
    assert_eq!(
        (
            t[(ix(0, r), ix(1, c))],
            t[(ix(1, r), ix(0, c))],
            t[(ix(2, r), ix(1, c))]
        ),
        (1, 2, 5)
    );
}

#[test]
#[entype]
fn at_mut_and_index_mut_write_one_cell() {
    use entype::iter::indices;

    let mut m: Matrix<U2, U3, i32> = Matrix::new([[1, 2, 3], [4, 5, 6]]);
    *m.at_mut(U0, U1) = 20;
    m[(U1, U2)] += 60;
    assert_eq!(m, Matrix::new([[1, 20, 3], [4, 5, 66]]));

    // With a labeled size, `indices` gives proofs for every cell.
    let rows = entype!(2);
    let cols = entype!(3);
    let mut m = Matrix::from_fn_with(rows, cols, |_, _| 0);
    for r in indices(rows) {
        for c in indices(cols) {
            m[(r, c)] = *r * 10 + *c;
        }
    }
    assert_eq!(m[(ix(1, rows), ix(2, cols))], 12);
}

#[test]
#[entype]
fn boxed_constructors_build_what_the_plain_ones_do() {
    use entype::iter::{FixedIterator, range};

    let items = || range(Z, U6).map(|i| i as i32);
    let s: Box<Matrix<U2, U3, i32>> = Matrix::shape_boxed(U2::default(), U3::default(), items());
    assert_eq!(*s, Matrix::shape(U2::default(), U3::default(), items()));
    let e: Box<Matrix<U3, U2, f64>> = Matrix::eye_boxed(U3::default(), U2::default());
    assert_eq!(*e, Matrix::eye(U3::default(), U2::default()));
    let d: Array<U2, i32> = [5, 7].into();
    let g = Matrix::from_diag_boxed(U2::default(), U3::default(), d);
    assert_eq!(*g, Matrix::new([[5, 0, 0], [0, 7, 0]]));

    // A labeled shape, boxed.
    let n = entype!(3);
    let l = Matrix::from_diag_boxed(n, n, range(Z, n).map(|i| i + 1));
    assert_eq!((l[(ix(2, n), ix(2, n))], l[(ix(2, n), ix(1, n))]), (3, 0));

    // 8 MiB, more than a test thread's stack: it is built in place.
    type K = Static!(1024);
    let big: Box<Matrix<K, K, u64>> = Matrix::eye_boxed(K::default(), K::default());
    assert_eq!((big[(U0, U0)], big[(U1, U0)]), (1, 0));
}

#[test]
#[entype]
fn collect_builds_boxes_in_place() {
    use entype::iter::{FixedIterator, range};

    let m: Box<Matrix<U2, U3, usize>> = range(Z, U6).collect();
    assert_eq!(*m, Matrix::new([[0, 1, 2], [3, 4, 5]]));
    let a: Box<Array<U6, usize>> = range(Z, U6).collect();
    assert_eq!(**a, [0, 1, 2, 3, 4, 5]);

    let n = entype!(4);
    let b: Box<Array<_, usize>> = range(Z, n).map(|i| i * 10).collect();
    same_type(b.dim(), n);
    assert_eq!(**b, [0, 10, 20, 30]);
}
