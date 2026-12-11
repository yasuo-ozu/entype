//! Matrices whose shapes are computed rather than checked.
#![cfg(all(feature = "alloc", feature = "macros"))]

use core::convert::Infallible;
use entype::algebra::*;
use entype::array::*;
use entype::entype;
use entype::matrix::*;
use entype::nat::*;

fn same_type<T>(_: T, _: T) {}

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
    assert_eq!(*p.at(0, 0), 10);
    assert_eq!(*p.at(0, 1), 13);
    assert_eq!(*p.at(1, 0), 28);
    assert_eq!(*p.at(1, 1), 40);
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
    let expected = [
        [0, 5, 0, 10],
        [6, 7, 12, 14],
        [0, 15, 0, 20],
        [18, 21, 24, 28],
    ];
    for (r, row) in expected.iter().enumerate() {
        for (c, want) in row.iter().enumerate() {
            assert_eq!(k.at(r, c), want, "at ({r}, {c})");
        }
    }
}

#[test]
#[entype]
fn a_dynamic_shape_is_carried_symbolically() {
    let rows = entype!(2);
    let cols = entype!(3);
    let m = Matrix::from_fn_with(rows, cols, |r, c| (r * 3 + c) as i32);
    assert_eq!(*m.at(1, 2), 5);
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

    // And the two strictly decided rows, which static numbers reach.
    let two = Matrix::from_fn_with(one, U2::default(), |_, _| 1);
    let five = Matrix::from_fn_with(U5::default(), one, |_, _| 1);
    let err: LengthMismatch = two.dot(&five).unwrap_err(); // Less
    assert_eq!(err, LengthMismatch { left: 2, right: 5 });

    let five = Matrix::from_fn_with(one, U5::default(), |_, _| 1);
    let two = Matrix::from_fn_with(U2::default(), one, |_, _| 1);
    let err: LengthMismatch = five.dot(&two).unwrap_err(); // Greater
    assert_eq!(err, LengthMismatch { left: 5, right: 2 });
}
