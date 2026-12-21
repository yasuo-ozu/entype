//! `if_equal` and `Rewrite`: once a run-time check shows that a label holds the
//! value of a number, what has the label in its type is cast to the same with
//! the number in its place.
//!
//! The compile-fail half, that the proof stays in its callback and replaces
//! only its own label, is in `tests/ui`.
#![cfg(feature = "macros")]

use entype::algebra::*;
use entype::entype;
#[cfg(feature = "alloc")]
use entype::iter::IntoFixedIterator;
use entype::iter::{FixedIterator, range};
use entype::nat::*;
use entype::scope::if_equal;

/// Compiles only when both arguments have the same type.
fn same_type<T>(_: T, _: T) {}

#[test]
#[entype]
fn the_callback_runs_only_when_the_values_agree() {
    let a = entype!(5);
    let b = entype!(5);
    let c = entype!(2);
    assert_eq!(if_equal(a, b, |rw| rw.number(b).value()), Some(5));
    assert_eq!(if_equal(c, b, |_| ()), None);
    assert_eq!(
        if_equal(U5::default(), b, |rw| rw.number(b).value()),
        Some(5)
    );
    assert_eq!(if_equal(U4::default(), b, |_| ()), None);
    assert_eq!(
        if_equal(c.nat_add(U3::default()), b, |rw| rw.number(b).value()),
        Some(5)
    );
    assert_eq!(if_equal(a.nat_add(c), b, |_| ()), None);

    // A callback that does not run has no effect.
    let mut ran = false;
    assert_eq!(if_equal(c, b, |_| ran = true), None);
    assert!(!ran);
}

#[test]
#[entype]
fn a_rewrite_replaces_the_label_in_every_term() {
    let a = entype!(4);
    let b = entype!(4);
    let c = entype!(3);
    if_equal(a, b, |rw| {
        // The label itself, and numbers without it.
        same_type(rw.number(b), a);
        same_type(rw.number(a), a);
        same_type(rw.number(c), c);
        same_type(rw.number(U5::default()), U5::default());
        // Sums and products come out in normal form.
        same_type(rw.number(a.nat_add(b)), a.nat_add(a));
        same_type(rw.number(a.nat_add(b)), U2::default().nat_mul(a));
        same_type(
            rw.number(b.nat_mul(c).nat_add(U3::default())),
            a.nat_mul(c).nat_add(U3::default()),
        );
        same_type(rw.number(a.nat_mul(b)), a.nat_mul(a));
        same_type(rw.number(b.nat_mul(b).nat_mul(c)), a.nat_mul(a).nat_mul(c));
        // The values stay.
        assert_eq!(rw.number(a.nat_add(b)).value(), 8);
        assert_eq!(rw.number(b.nat_mul(b).nat_mul(c)).value(), 48);
    });
}

#[test]
#[entype]
fn the_replacement_can_be_static_or_a_sum() {
    let a = entype!(2);
    let b = entype!(5);
    let c = entype!(3);
    // `b` is 5: it becomes a static number, and folds into the constant.
    if_equal(U5::default(), b, |rw| {
        same_type(rw.number(b), U5::default());
        same_type(rw.number(b.nat_add(U3::default())), U8::default());
        same_type(
            rw.number(b.nat_mul(b).nat_add(c)),
            c.nat_add(U25::default()),
        );
    });
    // `b` is `a + c`, a label below it and one above.
    if_equal(a.nat_add(c), b, |rw| {
        same_type(rw.number(b), a.nat_add(c));
        same_type(rw.number(b.nat_mul(a)), a.nat_mul(a).nat_add(a.nat_mul(c)));
        assert_eq!(rw.number(b.nat_mul(a)).value(), 10);
    });
}

#[test]
#[entype]
fn the_lowest_label_can_be_replaced_by_a_higher_one() {
    let a = entype!(3);
    let b = entype!(7);
    let c = entype!(3);
    if_equal(c, a, |rw| {
        same_type(rw.number(a), c);
        same_type(rw.number(a.nat_add(b).nat_add(c)), b.nat_add(c).nat_add(c));
        same_type(rw.number(a.nat_mul(b).nat_mul(c)), b.nat_mul(c).nat_mul(c));
    });
}

#[test]
#[entype]
fn a_fixed_iterator_takes_the_rewritten_count() {
    let a = entype!(4);
    let b = entype!(4);
    let sum = if_equal(a, b, |rw| {
        // Counts `b` and `a`: one type after the rewrite.
        let xs = rw.fixed_iter(range(Z, b));
        let ys = range(Z, a).map(|i| i * 10);
        xs.zip_exact(ys)
            .map(|(p, q)| p + q)
            .into_iter()
            .sum::<usize>()
    });
    assert_eq!(sum, Some(11 * (1 + 2 + 3)));

    // From the back too.
    let back = if_equal(a, b, |rw| {
        let mut v = [0; 4];
        for (slot, x) in v.iter_mut().zip(rw.fixed_iter(range(Z, b)).rev()) {
            *slot = x;
        }
        v
    });
    assert_eq!(back, Some([3, 2, 1, 0]));
}

#[cfg(feature = "alloc")]
mod with_alloc {
    use super::*;
    use core::convert::Infallible;
    use entype::array::Array;
    use entype::matrix::Matrix;
    use std::cell::Cell;
    use std::rc::Rc;

    #[test]
    #[entype]
    fn an_array_takes_the_rewritten_length() {
        let a = entype!(3);
        let b = entype!(3);
        // Lengths `a + b` and `2 * a`.
        let x: Array<_, _> = range(Z, a.nat_add(b)).map(|i| i as u32).collect();
        let y: Array<_, _> = range(Z, U2::default().nat_mul(a))
            .map(|i| i as u32 * 10)
            .collect();
        let at = x.as_ptr();
        let z: Array<_, _> = if_equal(a, b, |rw| {
            let x = rw.array(x);
            // A run-time length keeps its elements where they are.
            assert_eq!(x.as_ptr(), at);
            x.into_fixed_iter()
                .zip_exact(y.into_fixed_iter())
                .map(|(p, q)| p + q)
                .collect()
        })
        .unwrap();
        assert_eq!(z[..], [0, 11, 22, 33, 44, 55]);
    }

    #[test]
    #[entype]
    fn an_array_whose_length_becomes_static_moves_inline() {
        let b = entype!(4);
        let v = range(Z, b).map(|i| i as u64).collect();
        let w: Array<U4, u64> = if_equal(U4::default(), b, |rw| rw.array(v)).unwrap();
        assert_eq!(w[..], [0, 1, 2, 3]);
        assert_eq!(core::mem::size_of_val(&w), 4 * 8);
    }

    #[test]
    #[entype]
    fn a_rewritten_array_drops_each_element_once() {
        struct Counted(Rc<Cell<usize>>);
        impl Drop for Counted {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        let drops = Rc::new(Cell::new(0));
        {
            let a = entype!(5);
            let b = entype!(5);
            // Into a static length.
            let v = range(Z, b).map(|_| Counted(drops.clone())).collect();
            drop(if_equal(U5::default(), b, |rw| rw.array(v)));
            assert_eq!(drops.get(), 5);
            // Into another run-time length.
            let v = range(Z, b.nat_add(b))
                .map(|_| Counted(drops.clone()))
                .collect();
            drop(if_equal(a, b, |rw| rw.array(v)));
            assert_eq!(drops.get(), 15);
        };
    }

    #[test]
    #[entype]
    fn a_static_array_or_matrix_is_only_moved() {
        struct Counted(Rc<Cell<usize>>);
        impl Drop for Counted {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        let drops = Rc::new(Cell::new(0));
        {
            let a = entype!(2);
            let b = entype!(2);
            let v: Array<U3, Counted> = range(Z, U3::default())
                .map(|_| Counted(drops.clone()))
                .collect();
            let m = Matrix::from_fn_with(U2::default(), U3::default(), |r, c| r * 3 + c);
            let (v, m) = if_equal(a, b, |rw| (rw.array(v), rw.matrix(m))).unwrap();
            assert_eq!(drops.get(), 0);
            assert_eq!((*m.at(U0, U2), *m.at(U1, U0)), (2, 3));
            drop(v);
            assert_eq!(drops.get(), 3);
        };
    }

    #[test]
    #[entype]
    fn a_matrix_becomes_square() {
        use entype::proof::UsizeBounds;

        let r = entype!(3);
        let c = entype!(3);
        let m = Matrix::from_fn_with(r, c, |i, j| i * 3 + j);
        // With `c` replaced by `r`, the matrix is `r` by `r`, so it
        // multiplies with itself and the product cannot fail.
        let corner = if_equal(r, c, |rw| {
            let m = rw.matrix(m);
            let square: Result<_, Infallible> = m.dot(&m);
            let square = square.unwrap();
            let zero = 0.below(square.rows()).unwrap();
            *square.at(zero, zero)
        });
        // Row 0 is 0, 1, 2 and column 0 is 0, 3, 6.
        assert_eq!(corner, Some(3 + 12));
    }
}
