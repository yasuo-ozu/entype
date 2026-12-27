# entype

<p align="center">
  <img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/logo.png" alt="entype logo" width="320" />
</p>

[![crates.io](https://img.shields.io/crates/v/entype)](https://crates.io/crates/entype)
[![docs.rs](https://img.shields.io/docsrs/entype)](https://docs.rs/entype)
[![CI](https://github.com/yasuo-ozu/entype/actions/workflows/ci.yml/badge.svg)](https://github.com/yasuo-ozu/entype/actions/workflows/ci.yml)
[![Checks](https://github.com/yasuo-ozu/entype/actions/workflows/checks.yml/badge.svg)](https://github.com/yasuo-ozu/entype/actions/workflows/checks.yml)
[![MSRV 1.88](https://img.shields.io/github/actions/workflow/status/yasuo-ozu/entype/msrv.yml?branch=main&label=MSRV%201.88)](https://github.com/yasuo-ozu/entype/actions/workflows/msrv.yml)
![no_std](https://img.shields.io/badge/no__std-yes-green.svg)

Dependent types for numbers, in Rust. A type can depend on a number, even
one known only at run time, and the compiler checks the arithmetic. So an
array can keep its length in its type, even when the length comes from
input.

A number is one of two kinds:

- A *static number* is known at compile time, like `U3`. Its type
  implements `Static`.
- A *labeled number* is known only at run time. `entype!` gives it a label, a
  type that stands for its value. Its type is a `Poly`, which holds labels.

The trait `Nat` covers both kinds. You add, subtract, multiply and compare
numbers, and the compiler checks the results in their types. A check at run
time, such as `i.below(n)`, gives a proof whose type states what it found. The
numbers are natural numbers: lengths, counts and indices, and the sums,
differences, products, `min` and `max` of them.

```rust
# #[cfg(all(feature = "alloc", feature = "macros"))] {
use entype::algebra::Z;
use entype::array::Array;
use entype::entype;
use entype::iter::{FixedIterator, range};

#[entype]
fn pairs(x: usize, y: usize) -> usize {
    let n = entype!(x); // a label: a number with a type of its own
    let m = entype!(y);
    let a: Array<_, _> = range(Z, n + m).collect(); // length n + m
    let b: Array<_, _> = range(Z, m + n).map(|i| i * 10).collect(); // length m + n
    // n + m and m + n have the same type, so this needs no length check.
    let pairs: Array<_, _> = a.fixed_iter().zip_exact(b.fixed_iter()).collect();
    assert_eq!(pairs.as_slice()[6], (&6, &60));
    pairs.len()
}
assert_eq!(pairs(3, 4), 7);
# }
```

## Features

| Feature | Default | What it adds |
|---|---|---|
| `macros` | yes | `#[entype]`, which makes labels safely, and `Static!` and `Nat!`. Needs Rust 1.88 |
| `alloc` | yes | An `Array` of a labeled length |
| `std` | | Links `std`, and nothing more. Turns on `alloc` |
| `serde` | | `Serialize` and `Deserialize` for most types. Turns on `alloc` |

With `serde`, these are the exceptions:

- A labeled number serializes but does not deserialize.
- An `Array` deserializes only with a static length.

The crate is `no_std` and needs no dependencies. The `macros` feature adds
two: `entype-macros` and proc-macro-unique. proc-macro-unique runs
`cargo metadata` through the `cargo_metadata` crate.

On Rust older than 1.91, cargo must pick versions of these crates that build
on your Rust. Do one of these:

- Use cargo's resolver 3. It is the default for edition 2024.
- Set `incompatible-rust-versions = "fallback"`.

## Numbers

A static number is a type, written in base eight:

- `Z` is zero.
- `Dk<N>`, from `D0` to `D7`, is `8N + k`.

Use the names `U0` to `U64`, or `Static!(n)` for larger numbers, which needs the
`macros` feature. Each number has exactly one type, so `Sum<U3, U4>` is `U7`.
Base eight keeps the types small, so code compiles fast.

Numbers take `+`, `*` and `-`, the operators of `core::ops`. `-` compiles
only where the types prove that the result is not negative. `U0` to `U64` are
values too, so `U3 + U4` is the `U7` that `Sum<U3, U4>` names. `max` and `min`
are methods. Any two numbers compare by their values, with `==`, `<` and the
rest.

```rust
use entype::algebra::{NatMax, Sum, U3, U4, U7};
use entype::nat::Nat;

let seven: Sum<U3, U4> = U3 + U4; // checked at compile time
let _: U7 = seven;
let _: U4 = seven - U3;
let _: U4 = U3.max(U4);
assert!(U3 < seven && seven == 7);
assert_eq!(<U7 as Nat>::STATIC, Some(7));
```

Every number known only at run time is built from labels, and only `entype!`
makes labels. Each label has a type of its own. Arithmetic on labels gives a
labeled number, a `Poly`, whose type is a polynomial in the labels. So
`n + m` and `m + n` have the same type, and `(n + m) - m` has the type of
`n`. A number does not mix with a `usize`, because a `usize` has no label.
For plain arithmetic, use `*n`, the value of `n` as a `usize`.

You never write these types. Generic code takes numbers as type parameters,
`N: Nat`, which covers both kinds. It states each operation as a bound, such as
`N: NatAdd<M>`, which lets it write `n + m`. (`NatAdd` has `core::ops::Add` as a
supertrait, and says that the sum is a number.) `Nat!`, with the `macros`
feature, writes the type of an expression over numbers. `Compare` gives what the
types prove about the order of two numbers. In a bound, write a constant as
`U3`, `Static!(100)` or `Nat!(1 + 2)`, not as `Sum<U1, U2>`: rustc would have to
work that out there, and it cannot. See `algebra` and `nat`.

```rust
# #[cfg(feature = "macros")] {
use entype::algebra::{NatAdd, NatMul, U2, U3};
use entype::nat::Nat;

/// `n + 2m`, for any numbers, static or labeled.
fn widen<N, M>(n: N, m: M) -> Nat!(N + M * 2)
where
    M: NatMul<U2>,
    N: NatAdd<Nat!(M * 2)>,
{
    n + m * U2
}
assert_eq!(widen(U3, U2), 7);
#[entype::entype]
fn labeled(x: usize) -> usize {
    let n = entype!(x);
    let wide = widen(n, U3); // `n + 6`
    assert_eq!(wide, n + U3 * U2); // the same type
    wide.value()
}
assert_eq!(labeled(1), 7);
# }
```

## Labels

Put `#[entype]` on a function. In its body, `entype!` makes labels:

- `let n = entype!(v);` makes a label from `v`, a `usize`. If `v` is an
  iterator of exact size, such as a `Vec` or `0..k`, it makes a label from its
  length and gives back the iterator as a `FixedIterator` of that length. `v`
  can be any expression.
- `entype!(3)`, an integer literal, is the static number `U3`, not a label.
  For a label of a value you know, write an expression, as `entype!({ 3 })`.

Each call makes a new label, so a row count and a column count never mix up.

`entype!` can also go inside a statement: as an element of a tuple, a field of a
struct, or an argument of a call. For example, `let (x, n) = (f(), entype!(v));`
or `total += g(n, entype!(w));`. The code still runs in the order it is written.

The labels that one run of a block makes form a *context*. The rules:

- A label cannot leave its block.
- Two runs of one block never share labels.
- Labels of a block combine with the labels of the blocks around it.

So a loop can make a new label in each round and still use the labels from
outside:

```rust
# #[cfg(all(feature = "alloc", feature = "macros"))] {
use entype::algebra::Z;
use entype::array::Array;
use entype::entype;
use entype::iter::{FixedIterator, range};

#[entype]
fn rounds(len: usize, extras: &[usize]) -> usize {
    let n = entype!(len);
    let outer: Array<_, u32> = range(Z, n).map(|i| i as u32).collect(); // length n
    let mut count = 0;
    for &extra in extras {
        let k = entype!(extra); // a new label in each round
        let buf: Array<_, u32> = range(Z, n + k).map(|i| i as u32).collect();
        let (head, _) = buf.split_at(n); // the types prove n <= n + k
        let pairs: Array<_, _> = outer.fixed_iter().zip_exact(head.fixed_iter()).collect();
        count += pairs.len();
    }
    count
}
assert_eq!(rounds(3, &[1, 2]), 6);
# }
```

A label is a promise: every number of its type has the same value. The
promise always holds, because:

- Only `entype!` makes a label.
- A number gets the type of another number only after a check at run time.
  `Poly::same_as` and `if_equal` do this check. `if_equal` is below.

A generic function that mixes its caller's numbers with labels of its own
names each such label where `entype!` makes it, as `entype!(K @ extra)`, and
states the operations in the attribute's arguments, which become the bounds:

```rust
# #[cfg(feature = "macros")] {
use entype::algebra::U3;
use entype::entype;
use entype::nat::Nat;

#[entype(N + K - K)]                          // `K` is the label below
fn widen<N: Nat>(n: N, extra: usize) -> usize {
    let k = entype!(K @ extra);
    let back = n + k - k; // the caller's value again
    (n + k).value() + back.value()
}

#[entype]
fn caller(v: usize) -> usize {
    let n = entype!(v);
    widen(n, 2) + widen(U3::default(), 2)
}
assert_eq!(caller(5), (7 + 5) + (5 + 3));
# }
```

`#[entype(N + K - K)]` becomes the bounds `N: NatAdd<..>` and
`Sum<N, ..>: NatSub<..>`, with the label's type in place of `K`, for every
run of its block. These bounds let the body write `n + k` and `- k`. The name
`K` is only for the arguments, and for rustc's errors about the label. It is
not a variable or a type that code can use. The `scope` docs explain
contexts, keys and these bounds.

`#[entype]` takes these optional arguments:

- `entype = PATH` names this crate at another path.
- `id = N` gives the function the key made from the number `N`, instead of
  the key of its place.
- `root_key` gives the function the key that functions with only primitive
  parameters share, whatever its parameters.
- Equations of the function's type parameters, which become bounds.
  `#[entype(A = B + C)]` lets `fn f<A, B, C>(b: B, c: C) -> A` return `b + c`.
- Expressions alone, as `#[entype(B + C)]`. They give the same bounds, but
  leave the result free.

An equation or an expression may use `+`, `-`, `*`, parentheses, integers,
`max(..)` and `min(..)`. `Nat!` takes the same. An expression may also name
the function's labels, as above. An equation may not. Equations and
expressions also go on structs, enums, unions and `impl` blocks.

## Checks at run time

When the types cannot prove something, check it once at run time. The check
gives a proof:

- `if_equal(a, b, f)` checks that `a == b`, where `b` is a label. Then `f`
  can replace `b` with `a` in types. For example, an array of length `a + b`
  becomes an array of length `2 * a`.
- `i.below(n)`, `i.at_most(n)`, `i.above(m)` and `i.at_least(m)` check an
  order and give an `InRange` proof. `transit` chains two proofs: `n < m` and
  `m < k` give `n < k`.
- An array takes a proof as an index, and skips the bounds check.
  `indices(n)` gives each index below `n` as such a proof.

```rust
# #[cfg(all(feature = "alloc", feature = "macros"))] {
use entype::algebra::Z;
use entype::array::Array;
use entype::iter::{indices, range};
use entype::prelude::*;

#[entype]
fn checks(index: usize, len: usize) -> usize {
    let i = entype!(index);
    let n = entype!(len);
    let a: Array<_, _> = range(Z, n).map(|x| x * 10).collect();
    let p = i.at_most(n).unwrap(); // checked once: i <= n
    let head: Array<_, _> = a.fixed_iter().take(p).collect(); // length i
    let mut sum = 0;
    for j in indices(n) {
        sum += a[j]; // j < n is proved: no bounds check
    }
    sum + head.len()
}
assert_eq!(checks(2, 4), 60 + 2);
# }
```

## Arrays and iterators

`Array<D, T>` has its length `D` in its type. It derefs to a `View<D, T>`,
which derefs to a slice. With a static length, it is stored inline, like
`[T; N]`. With a run-time length, it uses a `Box<[T]>`. `push`, `pop`,
`append` and `into_split_at` change the length in the type. `pop` on an empty
array does not compile.

A `FixedIterator` is an iterator whose count is a number. Its adapters keep
the count in the type. `collect` builds an `Array` of that length, a `Vec`, or
another collection.

Matrices whose sizes are in their types are in the `entype-matrix` crate.

```rust
# #[cfg(feature = "alloc")] {
use entype::algebra::{U2, U3, U4, Z};
use entype::array::Array;
use entype::iter::{FixedIterator, range};

let v: Array<U3, i32> = range(Z, U3::default()).map(|i| i as i32).collect(); // [0, 1, 2]
let w: Array<U3, i32> = [0, 1, 2].into(); // only a Rust array of length 3 fits
assert_eq!(v, w);
let longer: Array<U4, i32> = v.push(9);
let (rest, last) = longer.pop(); // `rest` has length U3 again
assert_eq!((rest[U2], last), (2, 9));
# }
```

## Numbers in structs

A struct can keep a number in a field, and the lengths of its arrays in its
type. Make the struct generic over the number. Then it takes a static length
or a labeled one. `Nat!` writes a length made from the number, such as
`Nat!(N + 1)`. `#[entype(N + 1)]` on the struct adds the bounds that this
needs. A labeled number cannot leave its block, and neither can a struct that
holds one.

```rust
# #[cfg(all(feature = "alloc", feature = "macros"))] {
use entype::algebra::{U1, U3, Z};
use entype::array::Array;
use entype::entype;
use entype::iter::{FixedIterator, range};
use entype::nat::Nat;

/// `rows` values, and their running sums from 0. There is one more sum.
#[entype(N + 1)]
struct Table<N> {
    rows: N,
    xs: Array<N, u64>,
    sums: Array<Nat!(N + 1), u64>,
}

// A static length.
let t = Table { rows: U3::default(), xs: [1, 2, 3].into(), sums: [0, 1, 3, 6].into() };
// The types prove `rows < rows + 1`, so this index needs no check.
assert_eq!(t.sums[t.rows], t.xs.iter().sum());

// A length known at run time.
#[entype]
fn total(values: &[u64]) -> u64 {
    let n = entype!(values.len());
    let mut acc = 0;
    let t = Table {
        rows: n,
        xs: range(Z, n).map(|i| values[i]).collect(),
        sums: range(Z, n + U1)
            .map(|i| {
                let sum = acc;
                acc += values.get(i).unwrap_or(&0);
                sum
            })
            .collect(),
    };
    assert_eq!(t.xs.len(), values.len());
    t.sums[t.rows] // no check here either
}
assert_eq!(total(&[1, 2, 3, 4]), 10);
# }
```

## Cost

<p>
<img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/bench/plots/static-add-us.svg" width="250" alt="Line chart of the compile time of one add check at 8, 16, 32 and 48 bits: entype rises from 51 to 415 µs, typenum from 42 to 1,248 µs; entype is above typenum at 8 bits only.">
<img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/bench/plots/static-sub-us.svg" width="250" alt="Line chart of the compile time of one sub check at 8, 16, 32 and 48 bits: entype rises from 120 to 495 µs, typenum from 141 to 2,819 µs.">
<img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/bench/plots/static-mul-us.svg" width="250" alt="Line chart of the compile time of one mul check at 8, 16, 32 and 48 bits: entype rises from 44 to 2,312 µs, typenum from 8 to 5,145 µs; the two cross between 16 and 32 bits.">
<img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/bench/plots/static-min-us.svg" width="250" alt="Line chart of the compile time of one min check at 8, 16, 32 and 48 bits: entype rises from 55 to 367 µs, typenum from 65 to 864 µs; entype is below typenum at every width.">
<img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/bench/plots/static-max-us.svg" width="250" alt="Line chart of the compile time of one max check at 8, 16, 32 and 48 bits: entype rises from 70 to 356 µs, typenum from 53 to 796 µs; entype is above typenum at 8 bits only.">
<img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/bench/plots/static-cmp-us.svg" width="250" alt="Line chart of the compile time of one cmp check at 8, 16, 32 and 48 bits: entype rises from 48 to 315 µs, typenum from 35 to 771 µs; entype is above typenum at 8 bits only.">
</p>

<p>
<img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/bench/plots/poly-add.svg" width="640" alt="Log-scale line chart of the compile time of one add from 8 to 64 bits: of two static numbers it rises from 42 µs to 1.7 ms in typenum and from 51 to 588 µs in entype; of two polynomials it rises from 236 to 843 µs in shape 2:2:1 and from 416 µs to 2.7 ms in shape 8:8:4.">
</p>

<p>
<img src="https://raw.githubusercontent.com/yasuo-ozu/entype/main/bench/plots/poly-mul.svg" width="640" alt="Log-scale line chart of the compile time of one mul from 8 to 64 bits: of two static numbers it rises from 8 µs to 9.9 ms in typenum and from 44 µs to 3.8 ms in entype; of two polynomials it rises from 2.5 to 71 ms in shape 2:2:1 and from 49 to 890 ms in shape 8:8:4.">
</p>

## Limits

- Labeled numbers subtract only when the types prove the result is not
  negative. Division, `Log2` and the like take static numbers only. In other
  cases, use `value()` and plain `usize` math, then pass the result to
  `entype!` to make a label.
- `if_equal` replaces one label. It cannot use an equation such as
  `n + m == k + 1`.
- A static number cannot come from a run-time `usize`. Use `entype!` to make a
  label instead.
- A label cannot outlive the block that makes it. Keeping one past its block
  is a borrow error.
- `entype!` works only in a function with `#[entype]`, and only in some places
  in a statement. Anywhere else, the error says what to write instead.
- `#[entype]` writes `::entype::` paths, so the crate must be a dependency named
  `entype`, or you pass `#[entype(entype = PATH)]`.

The `scope` module docs give the full rules for `#[entype]` and `entype!`.
