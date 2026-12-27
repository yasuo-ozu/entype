//! Matrices whose shapes are computed rather than checked.

use entype::algebra::*;
use entype::array::*;
use entype::entype;
use entype::nat::*;
use entype::proof::{InRange, Side, UsizeBounds};
use entype::scope::if_equal;
use entype_matrix::{Matrix, MatrixExt, RewriteMatrix, RowMajor};

fn same_type<T>(_: T, _: T) {}

/// A proof that `i` is below `bound`, to index a matrix of a labeled size.
fn ix<B: Side>(i: usize, bound: B) -> InRange<U0, usize, B> {
    i.below(bound).expect("index in range")
}

#[test]
fn a_static_product_has_a_static_shape() {
    let a = RowMajor::<U2, U3, i32>::from_fn_with(U2::default(), U3::default(), |r, c| {
        (r * 3 + c) as i32
    });
    let b = RowMajor::<U3, U2, i32>::from_fn_with(U3::default(), U2::default(), |r, c| {
        (r * 2 + c) as i32
    });
    // The shared dimension is `U3` on both sides.
    let p: RowMajor<U2, U2, i32> = a.dot(&b);
    // [[0,1,2],[3,4,5]] * [[0,1],[2,3],[4,5]] = [[10,13],[28,40]]
    assert_eq!(*p.at(U0, U0), 10);
    assert_eq!(*p.at(U0, U1), 13);
    assert_eq!(*p.at(U1, U0), 28);
    assert_eq!(*p.at(U1, U1), 40);
}

#[test]
fn kronecker_multiplies_both_dimensions() {
    let a = RowMajor::<U2, U2, i32>::from_fn_with(U2::default(), U2::default(), |r, c| {
        [[1, 2], [3, 4]][r][c]
    });
    let b = RowMajor::<U2, U2, i32>::from_fn_with(U2::default(), U2::default(), |r, c| {
        [[0, 5], [6, 7]][r][c]
    });
    let k: RowMajor<U4, U4, i32> = a.kron(&b);
    // Textbook 4x4 result.
    let expected = RowMajor::new([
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
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let m = RowMajor::from_fn_with(rows, cols, |r, c| (r * 3 + c) as i32);
    assert_eq!(*m.at(ix(1, rows), ix(2, cols)), 5);
    // The shape is the pair of named numbers, not a forgotten pair of numbers.
    same_type(m.nrows(), rows);
    same_type(m.ncols(), cols);
}

#[test]
#[entype]
fn a_kronecker_square_keeps_its_shape() {
    // The case the whole normal form exists for: `M (x) M` has dimensions
    // `R^2` by `C^2`, and `R^2` is a number that still says what it came from.
    let rows = entype!({ 2 });
    let cols = entype!({ 2 });
    let m = RowMajor::from_fn_with(rows, cols, |r, c| (r + c) as i32);
    let k = m.kron(&m);
    assert_eq!(k.nrows().value(), 4);
    assert_eq!(k.ncols().value(), 4);
    // And it is the same shape as the product of the numbers, by type.
    same_type(k.nrows(), rows.nat_mul(rows));
    same_type(k.ncols(), cols.nat_mul(cols));
}

#[test]
#[entype]
fn equality_compares_the_cells() {
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let wide = RowMajor::from_fn_with(rows, cols, |_, _| 1);
    let same = RowMajor::from_fn_with(rows, cols, |_, _| 1);
    assert_eq!(wide, same);
    assert_eq!(wide, wide.clone());

    let differing = RowMajor::from_fn_with(rows, cols, |r, c| (r + c) as i32);
    assert_ne!(wide, differing);
}

#[test]
#[entype]
fn a_shared_dimension_of_two_labels_is_checked_on_purpose() {
    // The inner sizes have different labels, so `dot` does not compile until
    // a check at run time shows them equal. `if_equal` makes that check.
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let four = entype!({ 4 });
    let three = entype!({ 3 });
    let left = RowMajor::from_fn_with(rows, cols, |r, c| (r * 3 + c) as i32);

    // 3 and 4 differ, so there is no product.
    let wrong = RowMajor::from_fn_with(four, rows, |r, c| (r * 2 + c) as i32);
    assert!(if_equal(cols, four, |rw| left.dot(&rw.matrix(wrong))).is_none());

    // 3 and 3 agree: with `three` replaced by `cols`, the product is
    // `rows` by `rows`.
    let right = RowMajor::from_fn_with(three, rows, |r, c| (r * 2 + c) as i32);
    let p = if_equal(cols, three, |rw| left.dot(&rw.matrix(right))).expect("3 == 3");
    same_type(p.nrows(), rows);
    same_type(p.ncols(), rows);
}

#[test]
#[entype]
fn a_named_shared_dimension_needs_no_check() {
    // With a name on the shared dimension the type fixes it, and the values
    // cannot disagree: one label holds one value.
    let rows = entype!({ 2 });
    let inner = entype!({ 3 });
    let left = RowMajor::from_fn_with(rows, inner, |r, c| (r * 3 + c) as i32);
    let right = RowMajor::from_fn_with(inner, rows, |r, c| (r * 2 + c) as i32);
    let p = left.dot(&right);
    assert_eq!(p.nrows().value(), 2);
    assert_eq!(p.ncols().value(), 2);
}

#[test]
#[entype]
fn shape_takes_rows_times_cols_items_row_by_row() {
    use entype::iter::{FixedIterator, range};

    let m = RowMajor::shape(U2::default(), U3::default(), range(Z, U6::default()));
    same_type(m.nrows(), U2::default());
    same_type(m.ncols(), U3::default());
    assert_eq!((*m.at(U0, U2), *m.at(U1, U0)), (2, 3));

    // With labeled numbers, the count of `rows * cols` items is their product.
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let cells: Array<_, i32> = range(Z, rows * cols).map(|k| k as i32 * 10).collect();
    let m = RowMajor::shape(rows, cols, cells);
    assert_eq!(
        (m[(ix(0, rows), ix(2, cols))], m[(ix(1, rows), ix(0, cols))]),
        (20, 30)
    );
}

#[test]
fn zeros_ones_and_eye() {
    let z: RowMajor<U2, U3, i32> = RowMajor::zeros(U2::default(), U3::default());
    let o: RowMajor<U2, U3, f64> = RowMajor::ones(U2::default(), U3::default());
    let i: RowMajor<U2, U3, u8> = RowMajor::eye(U2::default(), U3::default());
    assert_eq!(z, RowMajor::new([[0, 0, 0], [0, 0, 0]]));
    assert_eq!(o, RowMajor::new([[1.0; 3]; 2]));
    assert_eq!(i, RowMajor::new([[1, 0, 0], [0, 1, 0]]));
}

#[test]
fn new_takes_a_rust_array_of_rows() {
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    assert_eq!((*m.at(U0, U2), *m.at(U1, U0)), (3, 4));

    // The items move in: they need not be `Copy` or `Clone`.
    let s: RowMajor<U1, U2, String> = RowMajor::new([["a".to_string(), "b".to_string()]]);
    assert_eq!(s.at(U0, U1), "b");

    // No rows, or no columns. With no rows, `[]` does not say how long a row
    // is, so the array's type is given.
    let none: RowMajor<U0, U3, i32> = RowMajor::new([] as [[i32; 3]; 0]);
    assert_eq!((none.nrows().value(), none.ncols().value()), (0, 3));
    let empty_rows: RowMajor<U2, U0, i32> = RowMajor::new([[], []]);
    assert_eq!(empty_rows.nrows().value(), 2);
}

#[test]
#[entype]
fn from_diag_puts_the_smaller_count_of_items_on_the_diagonal() {
    use entype::iter::{FixedIterator, range};

    // Wide and tall: 2 items either way.
    let d: Array<U2, i32> = [5, 7].into();
    let wide = RowMajor::from_diag(U2::default(), U3::default(), d);
    let tall = RowMajor::from_diag(U3::default(), U2::default(), d);
    assert_eq!(wide, RowMajor::new([[5, 0, 0], [0, 7, 0]]));
    assert_eq!(tall, RowMajor::new([[5, 0], [0, 7], [0, 0]]));

    // A labeled `n` by `n + 1` takes `n` items: the types show `n` is smaller.
    let n = entype!({ 3 });
    let m = RowMajor::from_diag(n, n.nat_add(U1::default()), range(Z, n).map(|i| i + 1));
    assert_eq!((m.nrows().value(), m.ncols().value()), (3, 4));
    let (r, c) = (m.nrows(), m.ncols());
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
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    let s: RowMajor<U2, U3, String> = m.map(|x| x.to_string());
    assert_eq!(s.at(U1, U2), "6");

    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let m = RowMajor::from_fn_with(rows, cols, |r, c| r * 3 + c).map(|x| x * 10);
    same_type(m.nrows(), rows);
    assert_eq!(*m.at(ix(1, rows), ix(2, cols)), 50);
}

#[test]
fn a_matrix_turns_into_a_fixed_iterator_row_by_row() {
    use entype::iter::{Counted, FixedIterator, IntoFixedIterator};

    let mut m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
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

    let m: RowMajor<U2, U3, usize> = range(Z, U6::default()).collect();
    assert_eq!((*m.at(U0, U2), *m.at(U1, U0)), (2, 3));

    // `2 * 3` and `3 * 2` are one number, so a 2×3 collects into a 3×2.
    let t: RowMajor<U3, U2, usize> = m.into_fixed_iter().collect();
    assert_eq!((*t.at(U1, U0), *t.at(U2, U1)), (2, 5));
}

#[test]
#[entype]
fn reshape_keeps_the_cells_row_by_row() {
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    let t: RowMajor<U3, U2, i32> = m.clone().reshape(U3::default(), U2::default());
    assert_eq!((*t.at(U0, U1), *t.at(U1, U0), *t.at(U2, U1)), (2, 3, 6));
    let column: RowMajor<U6, U1, i32> = m.reshape(U6::default(), U1::default());
    assert_eq!(
        (*column.at(U0, U0), *column.at(U3, U0), *column.at(U5, U0)),
        (1, 4, 6)
    );

    // With labeled numbers, `rows * cols` and `cols * rows` are one number.
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let m = RowMajor::from_fn_with(rows, cols, |r, c| r * 3 + c);
    let t = m.reshape(cols, rows);
    same_type(t.nrows(), cols);
    same_type(t.ncols(), rows);
    let (r, c) = (t.nrows(), t.ncols());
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

    let mut m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    *m.at_mut(U0, U1) = 20;
    m[(U1, U2)] += 60;
    assert_eq!(m, RowMajor::new([[1, 20, 3], [4, 5, 66]]));

    // With a labeled size, `indices` gives proofs for every cell.
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let mut m = RowMajor::from_fn_with(rows, cols, |_, _| 0);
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
    let s: Box<RowMajor<U2, U3, i32>> =
        RowMajor::shape_boxed(U2::default(), U3::default(), items());
    assert_eq!(*s, RowMajor::shape(U2::default(), U3::default(), items()));
    let e: Box<RowMajor<U3, U2, f64>> = RowMajor::eye_boxed(U3::default(), U2::default());
    assert_eq!(*e, RowMajor::eye(U3::default(), U2::default()));
    let d: Array<U2, i32> = [5, 7].into();
    let g = RowMajor::from_diag_boxed(U2::default(), U3::default(), d);
    assert_eq!(*g, RowMajor::new([[5, 0, 0], [0, 7, 0]]));

    // A labeled shape, boxed.
    let n = entype!({ 3 });
    let l = RowMajor::from_diag_boxed(n, n, range(Z, n).map(|i| i + 1));
    assert_eq!((l[(ix(2, n), ix(2, n))], l[(ix(2, n), ix(1, n))]), (3, 0));

    // 8 MiB, more than a test thread's stack: it is built in place.
    type K = Static!(1024);
    let big: Box<RowMajor<K, K, u64>> = RowMajor::eye_boxed(K::default(), K::default());
    assert_eq!((big[(U0, U0)], big[(U1, U0)]), (1, 0));
}

#[test]
fn collect_builds_a_box_in_place() {
    use entype::iter::{FixedIterator, range};

    let m: Box<RowMajor<U2, U3, usize>> = range(Z, U6).collect();
    assert_eq!(*m, RowMajor::new([[0, 1, 2], [3, 4, 5]]));
}

#[test]
#[entype]
fn a_product_works_in_generic_code() {
    fn product<R, I>(rows: R, inner: I) -> usize
    where
        R: NatMul<I> + NatMul<R>,
        I: NatMul<R>,
    {
        let left = RowMajor::from_fn_with(rows, inner, |r, c| r + c);
        let right = RowMajor::from_fn_with(inner, rows, |r, c| r * c);
        // The shared dimension is one number, so this cannot fail.
        let p = left.dot(&right);
        p.nrows().value()
    }

    let total = {
        let rows = entype!({ 2 });
        let inner = entype!({ 3 });
        product(rows, inner)
    };
    assert_eq!(total, 2);
}

#[test]
fn a_boxed_build_that_panics_drops_what_it_wrote() {
    use entype::iter::{FixedIterator, range};
    use std::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::rc::Rc;

    struct Counted(Rc<Cell<usize>>);
    impl Drop for Counted {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    let drops = Rc::new(Cell::new(0));
    let items = range(Z, U6).map(|i| {
        assert!(i < 4, "the fifth cell panics");
        Counted(drops.clone())
    });
    let built = catch_unwind(AssertUnwindSafe(|| {
        RowMajor::shape_boxed(U2::default(), U3::default(), items)
    }));
    assert!(built.is_err());
    assert_eq!(drops.get(), 4);
}

/// The shape of a matrix taken through `dyn`: `Matrix` is dyn-compatible.
fn dims<R: Nat, C: Nat, T>(m: &dyn Matrix<Rows = R, Cols = C, Elem = T>) -> (usize, usize) {
    (m.nrows().value(), m.ncols().value())
}

#[test]
fn a_dyn_matrix_has_at_dot_and_kron() {
    let a: RowMajor<U2, U3, i32> = RowMajor::new([[0, 1, 2], [3, 4, 5]]);
    let b: RowMajor<U3, U2, i32> = RowMajor::new([[0, 1], [2, 3], [4, 5]]);
    let da: &dyn Matrix<Rows = U2, Cols = U3, Elem = i32> = &a;
    let db: Box<dyn Matrix<Rows = U3, Cols = U2, Elem = i32>> = Box::new(b.clone());
    same_type(da.nrows(), U2::default());
    assert_eq!((dims(da), dims(&*db)), ((2, 3), (3, 2)));
    assert_eq!((*da.at(U1, U2), *db.at(U2, U0)), (5, 4));

    // Any mix of `dyn` and concrete operands.
    let p = a.dot(&b);
    assert_eq!(da.dot(&*db), p);
    assert_eq!(da.dot(&b), p);
    assert_eq!(a.dot(&*db), p);
    assert_eq!(db.kron(da), b.kron(&a));

    let mut c = a.clone();
    let dc: &mut dyn Matrix<Rows = U2, Cols = U3, Elem = i32> = &mut c;
    assert_eq!(*dc.at(U0, U1), 1);
}

#[test]
#[entype]
fn a_dyn_matrix_of_labeled_sizes_keeps_its_labels() {
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let a = RowMajor::from_fn_with(rows, cols, |r, c| (r * 3 + c) as i32);
    let b = RowMajor::from_fn_with(cols, rows, |r, c| (r * 2 + c) as i32);
    let da: &dyn Matrix<Rows = _, Cols = _, Elem = i32> = &a;
    let db: Box<dyn Matrix<Rows = _, Cols = _, Elem = i32> + '_> = Box::new(b.clone());
    same_type(da.nrows(), rows);
    same_type(db.nrows(), cols);
    assert_eq!((dims(da), dims(&*db)), ((2, 3), (3, 2)));
    assert_eq!(*da.at(ix(1, rows), ix(2, cols)), 5);

    let p = a.dot(&b);
    assert_eq!(da.dot(&*db), p);
    assert_eq!(da.dot(&b), p);
    assert_eq!(a.dot(&*db), p);
    let k = da.kron(&*db);
    same_type(k.nrows(), rows.nat_mul(cols));
    assert_eq!(k, a.kron(&b));
}
