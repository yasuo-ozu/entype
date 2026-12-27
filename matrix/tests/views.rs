//! Views, the in-place transpose, and joining matrices.

use entype::algebra::*;
use entype::array::Array;
use entype::entype;
use entype::iter::{FixedIterator, IntoFixedIterator, indices, range};
use entype::nat::*;
use entype::proof::{InRange, Side, UsizeBounds};
use entype_matrix::{Matrix, MatrixExt, MatrixMut, RowMajor, RowMajorView, axis};
use std::cell::Cell;
use std::rc::Rc;

fn same_type<T>(_: T, _: T) {}

/// A proof that `i` is below `bound`, to index a matrix of a labeled size.
fn ix<B: Side>(i: usize, bound: B) -> InRange<U0, usize, B> {
    i.below(bound).expect("index in range")
}

/// The elements of a matrix, row by row.
fn cells<M: Matrix>(m: &M) -> Vec<M::Elem>
where
    M::Elem: Clone,
{
    let (r, c) = (m.nrows().value(), m.ncols().value());
    // SAFETY: every position is in range.
    (0..r * c)
        .map(|k| unsafe { m.at_unchecked(k / c, k % c) }.clone())
        .collect()
}

/// A 2×3 matrix of strings, to catch a double drop or a leak.
fn strings() -> RowMajor<U2, U3, String> {
    RowMajor::from_fn_with(U2, U3, |r, c| format!("{r}{c}"))
}

/// The size of a reference to the view of `m`.
fn view_ref_size<M: Matrix>(_: &M) -> usize {
    size_of::<&M::View>()
}

/// The size of the reference `r`.
fn ref_size<T: ?Sized>(_: &T) -> usize {
    size_of::<&T>()
}

/// Counts how many times it is dropped.
struct Counted(Rc<Cell<usize>>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn a_view_is_a_matrix() {
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    let v: &RowMajorView<U2, U3, i32> = m.view();
    same_type(v.nrows(), U2);
    assert_eq!((*v.at(U1, U2), v[(U0, U1)]), (6, 2));
    assert_eq!(cells(v), [1, 2, 3, 4, 5, 6]);
    // `dot` and `kron` take views, and mix them with matrices.
    assert_eq!(v.dot(&m.view().t()), m.dot(&m.clone().t()));
    assert_eq!(v.kron(&m), m.kron(&m));
    // The view of a view is itself.
    assert!(std::ptr::eq(v.view(), v));
    assert_eq!(*v.view().row(U1), [4, 5, 6]);
    // A column is a pointer and two steps: static counts take no room.
    let c = m.col(U2);
    assert_eq!(cells(&c), [3, 6]);
    assert_eq!(cells(&c.row(U1)), [6]);
    assert_eq!(size_of_val(&c), 3 * size_of::<usize>());
}

#[test]
#[entype]
fn a_view_is_one_pointer_and_a_row_is_a_view() {
    let word = size_of::<usize>();
    assert_eq!(size_of::<&<RowMajor<U2, U3, i32> as Matrix>::View>(), word);
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    // Both counts labeled: only the matrix holds them, and the view points
    // to it.
    let both = RowMajor::from_fn_with(rows, cols, |r, c| format!("{r}{c}"));
    assert_eq!(view_ref_size(&both), word);
    assert_eq!(ref_size(both.view()), word);
    let half = RowMajor::from_fn_with(rows, U3, |r, c| r * 3 + c);
    assert_eq!(view_ref_size(&half), word);

    // A row is one pointer when `C` is static, and a pointer and the length
    // when it is labeled.
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    assert_eq!(ref_size(m.row(U0)), word);
    assert_eq!(ref_size(half.row(ix(1, rows))), word);
    assert_eq!(ref_size(both.row(ix(1, rows))), 2 * word);
    assert_eq!(*half.row(ix(1, rows)), [3, 4, 5]);
    assert_eq!(*both.row(ix(1, rows)), ["10", "11", "12"]);
    same_type(both.row(ix(0, rows)).dim(), cols);
}

#[test]
#[entype]
fn row_and_col_take_evidence() {
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    assert_eq!(*m.row(U0), [1, 2, 3]);
    assert_eq!(cells(&m.col(U1)), [2, 5]);
    same_type(m.row(U1).dim(), U3);
    same_type(m.col(U1).nrows(), U2);
    same_type(m.col(U1).ncols(), U1);

    let rows = entype!({ 3 });
    let cols = entype!({ 4 });
    let m = RowMajor::from_fn_with(rows, cols, |r, c| r * 10 + c);
    let row = m.row(ix(2, rows));
    same_type(row.dim(), cols);
    assert_eq!(row[ix(3, cols)], 23);
    let col = m.col(ix(1, cols));
    same_type(col.nrows(), rows);
    assert_eq!(cells(&col), [1, 11, 21]);
}

#[test]
#[entype]
fn rows_and_cols_yield_views_in_order() {
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    same_type(m.rows().count(), U2);
    same_type(m.cols().count(), U3);
    let rows: Vec<Vec<i32>> = m.rows().into_iter().map(|r| r.to_vec()).collect();
    assert_eq!(rows, [[1, 2, 3], [4, 5, 6]]);
    let cols: Vec<Vec<i32>> = m.cols().into_iter().map(|c| cells(&c)).collect();
    assert_eq!(cols, [[1, 4], [2, 5], [3, 6]]);

    let n = entype!({ 2 });
    let m = RowMajor::from_fn_with(n, U3, |r, c| r * 3 + c);
    same_type(m.rows().count(), n);
    let sums: Array<_, usize> = m.cols().map(|c| cells(&c).iter().sum()).collect();
    assert_eq!(*sums, [3, 5, 7]);
    let sums: Array<_, usize> = m.rows().map(|r| r.iter().sum()).collect();
    assert_eq!(*sums, [3, 12]);

    // The lanes of a strided view.
    let t = m.view().t();
    let rows: Vec<Vec<usize>> = t.rows().into_iter().map(|r| cells(&r)).collect();
    assert_eq!(rows, [[0, 3], [1, 4], [2, 5]]);
    same_type(t.cols().count(), n);
}

#[test]
#[entype]
fn writes_through_mutable_views_land_in_their_cells() {
    let mut m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    m.row_mut(U1)[U2] += 60;
    *m.col_mut(U0).at_mut(U1, U0) += 40;
    m.view_mut()[(U0, U1)] = 20;
    let v = m.view_mut();
    v.row_mut(U0)[U2] = 30;
    *v.col_mut(U1).t().at_mut(U0, U1) += 500;
    assert_eq!(m, RowMajor::new([[1, 20, 30], [44, 505, 66]]));

    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let mut m = RowMajor::from_fn_with(rows, cols, |_, _| String::new());
    for r in indices(rows) {
        let row = m.row_mut(r);
        for c in indices(cols) {
            row[c] = format!("{}{}", *r, *c);
        }
    }
    *m.view_mut().col_mut(ix(1, cols)).at_mut(ix(1, rows), U0) += "!";
    assert_eq!(cells(&m), ["00", "01", "02", "10", "11!", "12"]);
}

#[test]
#[entype]
fn rows_mut_and_cols_mut_live_at_once() {
    let mut m: RowMajor<U3, U2, i32> = RowMajor::new([[1, 2], [3, 4], [5, 6]]);
    let mut rows: Vec<_> = m.rows_mut().into_iter().collect();
    // Write through the rows out of order, while all of them live.
    rows[2][U1] *= 100;
    rows[0][U0] *= 100;
    rows[1][U1] *= 100;
    drop(rows);
    assert_eq!(m, RowMajor::new([[100, 2], [3, 400], [5, 600]]));

    let mut cols: Array<U2, _> = m.cols_mut().collect();
    *cols[U1].at_mut(U2, U0) += 1;
    *cols[U0].at_mut(U2, U0) += 1;
    assert_eq!(m, RowMajor::new([[100, 2], [3, 400], [6, 601]]));

    // A labeled shape, stored on the heap.
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let mut m = RowMajor::from_fn_with(rows, cols, |r, c| r * 3 + c);
    let mut views: Vec<_> = m.cols_mut().into_iter().collect();
    for (k, v) in views.iter_mut().enumerate().rev() {
        *v.at_mut(ix(1, rows), U0) += 10 * k;
    }
    drop(views);
    let mut views: Vec<_> = m.rows_mut().into_iter().collect();
    let (top, bottom) = views.split_at_mut(1);
    std::mem::swap(&mut top[0][ix(0, cols)], &mut bottom[0][ix(2, cols)]);
    drop(views);
    assert_eq!(cells(&m), [25, 1, 2, 3, 14, 0]);

    // Rows of a mutable view, of `String`s.
    let mut m = strings();
    let v = m.view_mut();
    for row in v.rows_mut() {
        row[U1].push('!');
    }
    let mut rows: Vec<_> = m.rows_mut().into_iter().collect();
    let (top, bottom) = rows.split_at_mut(1);
    std::mem::swap(&mut top[0][U0], &mut bottom[0][U2]);
    drop(rows);
    assert_eq!(cells(&m), ["12", "01!", "02", "10", "11!", "00"]);

    // Lanes of a strided mutable view: the rows of a column.
    let mut m: RowMajor<U2, U2, i32> = RowMajor::new([[1, 2], [3, 4]]);
    let mut col = m.col_mut(U1);
    for mut row in col.rows_mut() {
        *row.at_mut(U0, U0) = 0;
    }
    assert_eq!(m, RowMajor::new([[1, 0], [3, 0]]));
}

#[test]
#[entype]
fn t_transposes_in_place() {
    // Square and not, of `String`s.
    let m: RowMajor<U3, U3, String> = RowMajor::from_fn_with(U3, U3, |r, c| format!("{r}{c}"));
    let t = m.t();
    assert_eq!(
        cells(&t),
        ["00", "10", "20", "01", "11", "21", "02", "12", "22"]
    );
    let t: RowMajor<U3, U2, String> = strings().t();
    assert_eq!(cells(&t), ["00", "10", "01", "11", "02", "12"]);
    assert_eq!(t.t(), strings());

    // Wider shapes, with more than one cycle.
    for (r, c) in [(1, 7), (7, 1), (3, 5), (4, 6), (5, 8), (6, 6)] {
        transpose_labeled(r, c);
    }

    // A static number by a label.
    let n = entype!({ 3 });
    let m = RowMajor::from_fn_with(U2, n, |r, c| r * 3 + c);
    let t = m.t();
    same_type(t.nrows(), n);
    assert_eq!(cells(&t), [0, 3, 1, 4, 2, 5]);

    // No rows, or no columns.
    let none: RowMajor<U0, U3, String> = RowMajor::new([] as [[String; 3]; 0]);
    same_type(none.t().ncols(), U0);

    // Each element is dropped once.
    let drops = Rc::new(Cell::new(0));
    let m = RowMajor::from_fn_with(U2, U5, |_, _| Counted(drops.clone()));
    drop(m.t());
    assert_eq!(drops.get(), 10);
}

/// Transposes an `r × c` matrix of labeled size, and back.
#[entype]
fn transpose_labeled(r: usize, c: usize) {
    let rows = entype!(r);
    let cols = entype!(c);
    let m = RowMajor::from_fn_with(rows, cols, |i, j| (i, j));
    let t = m.clone().t();
    same_type(t.nrows(), cols);
    same_type(t.ncols(), rows);
    for i in indices(rows) {
        for j in indices(cols) {
            assert_eq!(t[(j, i)], (*i, *j));
        }
    }
    assert_eq!(t.t(), m);
}

#[test]
fn t_of_a_view_swaps_its_steps() {
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    let t = m.view().t();
    same_type(t.nrows(), U3);
    assert_eq!(cells(&t), [1, 4, 2, 5, 3, 6]);
    assert_eq!(cells(&t.row(U2)), [3, 6]);
    assert_eq!(cells(&m.col(U1).t()), [2, 5]);
}

#[test]
fn a_view_turns_into_a_fixed_iterator_row_by_row() {
    let m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    let col: Array<U2, i32> = m.col(U2).into_fixed_iter().copied().collect();
    assert_eq!(*col, [3, 6]);
    let t: Vec<i32> = m.view().t().into_iter().copied().collect();
    assert_eq!(t, [1, 4, 2, 5, 3, 6]);
    same_type(m.view().t().into_fixed_iter().count(), U6);
}

#[test]
#[entype]
fn push_row_and_push_column() {
    let m: RowMajor<U2, U2, String> =
        RowMajor::new([["a".into(), "b".into()], ["c".into(), "d".into()]]);
    let m = m.push_row(["e".to_string(), "f".to_string()]);
    same_type(m.nrows(), U3);
    let m = m.push_column(["x", "y", "z"].map(String::from));
    same_type(m.ncols(), U3);
    assert_eq!(cells(&m), ["a", "b", "x", "c", "d", "y", "e", "f", "z"]);

    // From a view's elements.
    let m: RowMajor<U1, U2, i32> = RowMajor::new([[1, 2]]);
    let first: Array<U2, i32> = m.row(U0).into_fixed_iter().copied().collect();
    let m = m.push_row(first);
    let last: Array<U2, i32> = m.col(U1).into_fixed_iter().copied().collect();
    let m = m.push_column(last);
    assert_eq!(cells(&m), [1, 2, 2, 1, 2, 2]);

    // A labeled shape: `n + 1` rows, `n + 1` columns.
    let n = entype!({ 2 });
    let m = RowMajor::from_fn_with(n, n, |r, c| r * 2 + c);
    let m = m.push_row(range(Z, n).map(|c| 40 + c));
    same_type(m.nrows(), n.nat_add(U1));
    let m = m.push_column(range(Z, n + U1).map(|r| 90 + r));
    same_type(m.ncols(), n.nat_add(U1));
    assert_eq!(cells(&m), [0, 1, 90, 2, 3, 91, 40, 41, 92]);
}

#[test]
#[entype]
fn concatenate_along_either_axis() {
    let a: RowMajor<U1, U2, String> = RowMajor::new([["a".into(), "b".into()]]);
    let b: RowMajor<U2, U2, String> =
        RowMajor::new([["c".into(), "d".into()], ["e".into(), "f".into()]]);
    let m = a.concatenate(axis::Rows, b);
    same_type(m.nrows(), U3);
    let tall: RowMajor<U3, U1, String> = RowMajor::new([["x".into()], ["y".into()], ["z".into()]]);
    let m = tall.concatenate(axis::Cols, m);
    same_type(m.ncols(), U3);
    assert_eq!(cells(&m), ["x", "a", "b", "y", "c", "d", "z", "e", "f"]);

    // Labeled: `r + s` rows, and `c + d` columns.
    let r = entype!({ 1 });
    let s = entype!({ 2 });
    let c = entype!({ 2 });
    let d = entype!({ 1 });
    let top = RowMajor::from_fn_with(r, c, |i, j| i * 10 + j);
    let bottom = RowMajor::from_fn_with(s, c, |i, j| 100 + i * 10 + j);
    let m = top.concatenate(axis::Rows, bottom);
    same_type(m.nrows(), r.nat_add(s));
    let right = RowMajor::from_fn_with(r + s, d, |i, _| 900 + i);
    let m = m.concatenate(axis::Cols, right);
    same_type(m.ncols(), c.nat_add(d));
    assert_eq!(cells(&m), [0, 1, 900, 100, 101, 901, 110, 111, 902]);
}

#[test]
#[entype]
fn stack_builds_from_rows_or_columns() {
    let m: RowMajor<U2, U3, i32> = RowMajor::stack(axis::Rows, U3, [[1, 2, 3], [4, 5, 6]]);
    assert_eq!(m, RowMajor::new([[1, 2, 3], [4, 5, 6]]));
    let m: RowMajor<U2, U3, String> = RowMajor::stack(
        axis::Cols,
        U2,
        [["a", "d"], ["b", "e"], ["c", "f"]].map(|c| c.map(String::from)),
    );
    assert_eq!(cells(&m), ["a", "b", "c", "d", "e", "f"]);

    // Labeled: `n` rows of `m` items, given as arrays.
    let n = entype!({ 2 });
    let k = entype!({ 3 });
    let lanes: Array<_, Array<_, usize>> = range(Z, n)
        .map(|r| range(Z, k).map(|c| r * 10 + c).collect())
        .collect();
    let m = RowMajor::stack(axis::Rows, k, lanes.clone());
    same_type(m.nrows(), n);
    same_type(m.ncols(), k);
    assert_eq!(cells(&m), [0, 1, 2, 10, 11, 12]);
    let t = RowMajor::stack(axis::Cols, k, lanes);
    same_type(t.nrows(), k);
    assert_eq!(cells(&t), [0, 10, 1, 11, 2, 12]);

    // No lanes: the length is given, so it is still known.
    let none = RowMajor::stack(axis::Rows, k, range(Z, U0).map(|_| range(Z, k)));
    assert_eq!((none.nrows().value(), none.ncols().value()), (0, 3));
}

#[test]
fn views_of_empty_matrices() {
    let none: RowMajor<U0, U3, i32> = RowMajor::new([] as [[i32; 3]; 0]);
    let cols: Vec<_> = none.cols().into_iter().collect();
    assert_eq!(cols.len(), 3);
    assert!(cols.iter().all(|c| c.nrows().value() == 0));
    let mut none = none;
    for c in none.cols_mut() {
        assert_eq!(c.nrows().value(), 0);
    }
    assert_eq!(none.view().t().ncols().value(), 0);
    let empty_rows: RowMajor<U2, U0, i32> = RowMajor::new([[], []]);
    assert_eq!(empty_rows.rows().into_iter().count(), 2);
}

#[test]
#[entype]
fn rows_of_labeled_empty_matrices() {
    let two = entype!({ 2 });
    let zero = entype!({ 0 });
    let mut m = RowMajor::from_fn_with(two, zero, |_, _| String::new());
    assert!(m.row(ix(1, two)).is_empty());
    assert!(m.rows_mut().into_iter().all(|r| r.is_empty()));
    let mut m = RowMajor::from_fn_with(zero, two, |_, _| String::new());
    assert_eq!(m.rows_mut().into_iter().count(), 0);
    assert!(m.cols().into_iter().all(|c| c.nrows().value() == 0));
}

#[test]
fn a_dyn_matrix_mut_writes_in_place() {
    let mut m: RowMajor<U2, U3, i32> = RowMajor::new([[1, 2, 3], [4, 5, 6]]);
    let d: &mut dyn MatrixMut<Rows = U2, Cols = U3, Elem = i32> = &mut m;
    *d.at_mut(U1, U2) = 60;
    assert_eq!((d.nrows().value(), *d.at(U1, U2)), (2, 60));
    // Views coerce to `dyn Matrix` too.
    let d: &dyn Matrix<Rows = U2, Cols = U3, Elem = i32> = m.view();
    assert_eq!(*d.at(U1, U2), 60);
    let c = m.col(U2);
    let d: &dyn Matrix<Rows = U2, Cols = U1, Elem = i32> = &c;
    assert_eq!(*d.at(U1, U0), 60);
    let d: &mut dyn MatrixMut<Rows = U2, Cols = U3, Elem = i32> = m.view_mut();
    *d.at_mut(U0, U0) = 10;
    assert_eq!(m[(U0, U0)], 10);
}

#[test]
#[entype]
fn views_drop_nothing() {
    let drops = Rc::new(Cell::new(0));
    {
        let n = entype!({ 3 });
        let mut m = RowMajor::from_fn_with(n, U2, |_, _| Counted(drops.clone()));
        let _ = m.view().t();
        let _: Vec<_> = m.rows_mut().into_iter().collect();
        let _ = m.col_mut(U1);
        assert_eq!(drops.get(), 0);
        let m = m.t().push_row(range(Z, n).map(|_| Counted(drops.clone())));
        assert_eq!(drops.get(), 0);
        drop(m);
        assert_eq!(drops.get(), 9);
    };
}
