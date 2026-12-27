//! `RewriteMatrix`: once `if_equal` shows that a label holds the value of a
//! number, a matrix with the label in its type is cast to the same matrix with
//! the number in its place.

use entype::algebra::*;
use entype::entype;
use entype::proof::UsizeBounds;
use entype::scope::if_equal;
use entype_matrix::{Matrix, MatrixExt, RewriteMatrix, RowMajor};
use std::cell::Cell;
use std::rc::Rc;

/// Counts how many times it is dropped.
struct Counted(Rc<Cell<usize>>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
#[entype]
fn a_static_matrix_is_only_moved() {
    let a = entype!({ 2 });
    let b = entype!({ 2 });
    let m = RowMajor::from_fn_with(U2::default(), U3::default(), |r, c| r * 3 + c);
    let m = if_equal(a, b, |rw| rw.matrix(m)).unwrap();
    assert_eq!((*m.at(U0, U2), *m.at(U1, U0)), (2, 3));
}

#[test]
#[entype]
fn a_matrix_becomes_square() {
    let r = entype!({ 3 });
    let c = entype!({ 3 });
    let m = RowMajor::from_fn_with(r, c, |i, j| i * 3 + j);
    // With `c` replaced by `r`, the matrix is `r` by `r`, so it
    // multiplies with itself and the product cannot fail.
    let corner = if_equal(r, c, |rw| {
        let m = rw.matrix(m);
        let square = m.dot(&m);
        let zero = 0.below(square.nrows()).unwrap();
        *square.at(zero, zero)
    });
    // Row 0 is 0, 1, 2 and column 0 is 0, 3, 6.
    assert_eq!(corner, Some(3 + 12));
}

#[test]
#[entype]
fn a_matrix_whose_shape_becomes_static_moves_inline() {
    let b = entype!({ 2 });
    let m = RowMajor::from_fn_with(U3::default(), b, |r, c| (r * 2 + c) as u64);
    let s: RowMajor<U3, U2, u64> = if_equal(U2::default(), b, |rw| rw.matrix(m)).unwrap();
    assert_eq!(s, RowMajor::new([[0, 1], [2, 3], [4, 5]]));
    assert_eq!(core::mem::size_of_val(&s), 6 * 8);
}

#[test]
#[entype]
fn a_rewritten_matrix_drops_each_element_once() {
    let drops = Rc::new(Cell::new(0));
    {
        let a = entype!({ 2 });
        let b = entype!({ 2 });
        // Into another run-time shape.
        let m = RowMajor::from_fn_with(a, b, |_, _| Counted(drops.clone()));
        let m = if_equal(a, b, |rw| rw.matrix(m)).unwrap();
        assert_eq!(drops.get(), 0);
        drop(m);
        assert_eq!(drops.get(), 4);
        // Into a static shape.
        let m = RowMajor::from_fn_with(U3::default(), b, |_, _| Counted(drops.clone()));
        let m = if_equal(U2::default(), b, |rw| rw.matrix(m)).unwrap();
        assert_eq!(drops.get(), 4);
        drop(m);
        assert_eq!(drops.get(), 10);
    };
}
