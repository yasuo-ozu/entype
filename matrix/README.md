# entype-matrix

Matrices whose numbers of rows and columns are numbers of
[entype](https://crates.io/crates/entype), so the types show the shape of a
product.

- The `Matrix` trait gives the numbers of rows and columns, and the elements.
  It is dyn-compatible. `MatrixExt` adds `at`, `dot` and `kron` to every
  matrix, `dyn Matrix` too.
- `at` takes evidence that the row and the column are in range, so it checks
  nothing at run time.
- `dot` is the matrix product. It takes a matrix whose rows have the type of
  this one's columns, so it cannot fail.
- `kron` is the Kronecker product. The types work out its shape.
- `view` borrows the whole matrix in place. `row` and `rows` borrow rows as
  `&View`s, and `col` and `cols` columns as views that are matrices too. Their
  `_mut` versions change the elements.
- `RowMajor<R, C, T>` stores the elements row by row, in one `Array` of length
  `R * C`. `t` transposes it in place. `push_row`, `push_column`,
  `concatenate` and `stack` join matrices, and the types give the new shape.

The crate is `no_std`, and needs `alloc`.

```rust
use entype::algebra::{U1, U2, U3};
use entype::nat::Nat;
use entype_matrix::{Matrix, MatrixExt, RowMajor};

// Static numbers: 2×3 · 3×2 is 2×2.
let a = RowMajor::from_fn_with(U2::default(), U3::default(), |r, c| r * 3 + c);
let b = RowMajor::from_fn_with(U3::default(), U2::default(), |r, c| r * 2 + c);
assert_eq!(*a.dot(&b).at(U1, U1), 40);

// Labeled numbers: rows×cols · cols×rows is rows×rows. `m.dot(&m)` does
// not compile: `cols` and `rows` are two numbers.
#[entype::entype]
fn labeled(r: usize, c: usize) -> usize {
    let rows = entype!(r);
    let cols = entype!(c);
    let m = RowMajor::from_fn_with(rows, cols, |r, c| r + c);
    let t = RowMajor::from_fn_with(cols, rows, |r, c| r * c);
    m.dot(&t).ncols().value()
}
assert_eq!(labeled(2, 3), 2);

// `kron` multiplies the dimensions: 2×3 ⊗ 3×2 is 6×6.
let k = a.kron(&b);
assert_eq!((k.nrows().value(), k.ncols().value()), (6, 6));
```
