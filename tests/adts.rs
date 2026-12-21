//! `#[entype(..)]` on structs, enums, unions and `impl` blocks, and expressions
//! alone: each equation or expression becomes predicates of the item's where
//! clause, so the item's numbers are related as written, and its users
//! satisfy them.
#![cfg(all(feature = "alloc", feature = "macros"))]
#![forbid(unsafe_code)]

use entype::algebra::{NatAdd, U1, U2, U3, U4, U6, Z};
use entype::array::Array;
use entype::entype;
use entype::iter::{FixedIterator, range};
use entype::nat::Nat;

/// `M` values, and their running sums from 0, which are one more.
#[entype(N = M + 1)]
struct Table<M, N> {
    xs: Array<M, u64>,
    sums: Array<N, u64>,
}

/// The struct's equation again: Rust does not carry a struct's where clause
/// into its `impl` blocks.
#[entype(N = M + 1)]
impl<M, N> Table<M, N> {
    fn lens(&self) -> (usize, usize) {
        (self.xs.len(), self.sums.len())
    }

    /// The sum of `xs`, the last running sum: `sums` is one longer.
    fn total(&self) -> u64 {
        (**self.sums)[self.sums.len() - 1]
    }
}

trait Size {
    fn size(&self) -> usize;
}

#[entype(N = M + 1)]
impl<M, N> Size for Table<M, N> {
    fn size(&self) -> usize {
        self.xs.len() + self.sums.len()
    }
}

#[test]
fn a_struct_with_static_numbers() {
    let t: Table<U3, U4> = Table {
        xs: [1, 2, 3].into(),
        sums: [0, 1, 3, 6].into(),
    };
    assert_eq!((t.lens(), t.total(), t.size()), ((3, 4), 6, 7));
}

/// A struct of labels from `entype!`: `n + 1` satisfies `N = M + 1`.
#[entype]
fn table_of(values: &[u64]) -> (usize, usize, u64) {
    let n = entype!(values.len());
    let mut acc = 0;
    let t = Table {
        xs: range(Z, n).map(|i| values[i]).collect(),
        sums: range(Z, n.nat_add(U1::default()))
            .map(|i| {
                let sum = acc;
                acc += values.get(i).unwrap_or(&0);
                sum
            })
            .collect(),
    };
    let (m, k) = t.lens();
    (m, k, t.total())
}

#[test]
fn a_struct_with_labels() {
    assert_eq!(table_of(&[1, 2, 3, 4]), (4, 5, 10));
}

/// An expression alone makes `Nat!(N + 1)` a length, with no type parameter
/// for it.
// `Nat!(N + 1)` expands to a long type, which is the point here.
#[allow(clippy::type_complexity)]
#[entype(N + 1)]
struct OneMore<N> {
    len: N,
    items: Array<Nat!(N + 1), u8>,
}

#[entype]
fn one_more(len: usize) -> usize {
    let n = entype!(len);
    let o = OneMore {
        len: n,
        items: range(Z, n.nat_add(U1::default()))
            .map(|i| i as u8)
            .collect(),
    };
    o.items.len() - o.len.value()
}

#[test]
fn an_expression_on_a_struct() {
    let o = OneMore {
        len: U2::default(),
        items: [1, 2, 3].into(),
    };
    assert_eq!((o.len.value(), o.items.len()), (2, 3));
    assert_eq!(one_more(4), 1);
}

/// A tuple struct: the where clause goes after its fields.
#[entype(B = A * 2)]
struct Twice<A, B>(A, B);

/// An enum, with `max`.
#[entype(B = max(A, 2))]
enum AtLeastTwo<A, B> {
    Given(A),
    Bound(B),
}

#[entype(B = max(A, 2))]
impl<A, B> AtLeastTwo<A, B> {
    fn value(&self) -> usize {
        match self {
            AtLeastTwo::Given(a) => a.value(),
            AtLeastTwo::Bound(b) => b.value(),
        }
    }
}

/// A union, like a struct.
#[entype(N + 1)]
union Either<N: Copy> {
    number: N,
    byte: u8,
}

#[test]
fn tuple_structs_enums_and_unions() {
    let t: Twice<U3, U6> = Twice(U3::default(), U6::default());
    assert_eq!(t.0.value() * 2, t.1.value());
    let low: AtLeastTwo<U1, U2> = AtLeastTwo::Bound(U2::default());
    let high: AtLeastTwo<U3, U3> = AtLeastTwo::Given(U3::default());
    assert_eq!((low.value(), high.value()), (2, 3));
    let _: Either<U4> = Either { byte: 1 };
    let _ = Either::<U4> {
        number: U4::default(),
    };
}

/// Expressions alone on a function: what makes `N + M`, `N * M` and
/// `max(N, M)` valid, with no result fixed.
#[entype(N + M, N * M, max(N, M))]
fn mix<N, M>(n: N, m: M) -> (usize, usize, usize) {
    (n.nat_add(m).value(), n.nat_mul(m).value(), n.max(m).value())
}

/// A lone type parameter is a number.
#[entype(N)]
fn value_of<N>(n: N) -> usize {
    n.value()
}

#[entype]
fn mix_labels(v: usize) -> (usize, usize) {
    let n = entype!(v);
    let (sum, product, _) = mix(n, n.nat_add(U1::default()));
    (sum, product)
}

#[test]
fn expressions_on_a_function() {
    assert_eq!(mix(U3::default(), U2::default()), (5, 6, 3));
    assert_eq!(mix_labels(4), (9, 20));
    assert_eq!(value_of(U4::default()), 4);
}
