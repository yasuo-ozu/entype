//! Several contexts: numbers of several contexts combine, ordered by their
//! keys, and a result with no label of the higher context left has the lower
//! number's own type again.
//!
//! Under `#[entype]`, a block that binds labels inside another one has a key
//! one level deeper, so the larger one. The order of keys itself, with contexts
//! of chosen keys, is tested in the crate's own tests (`src/algebra/form.rs`),
//! since only `#[entype]` makes contexts.
#![cfg(feature = "macros")]

use core::marker::PhantomData;
use entype::algebra::{
    AtMost, Less, NatAdd, NatCmp, NatMul, NatSub, Ordering as _, U0, U1, U2, U3, U4, U5,
};
use entype::entype;
use entype::nat::Nat;
use entype::poly::Poly;
use entype::scope::__private::After;
// What these tests read a label's key through: hidden, since code does not
// name it.
use entype::scope::__private::Context;

fn same_type<T>(_: T, _: T) {}

#[test]
#[entype]
fn a_label_and_a_lower_number_combine() {
    let n = entype!({ 3 });
    let m = entype!({ 7 });
    {
        let k = entype!({ 5 });
        // `n + k` and `k + n` are one type, in the context with the larger key.
        let nk = n.nat_add(k);
        same_type(nk, k.nat_add(n));
        assert_eq!(nk.value(), 8);
        // `(n + k) - k` is `n`'s own type again, and `(n + k) - n` is `k`.
        same_type(nk.nat_sub(k), n);
        same_type(nk.nat_sub(n), k);
        assert_eq!((nk.nat_sub(k).value(), nk.nat_sub(n).value()), (3, 5));
        // `2nk + m`.
        let e = U2::default().nat_mul(n).nat_mul(k).nat_add(m);
        assert_eq!(e.value(), 2 * 3 * 5 + 7);
        same_type(e, k.nat_mul(n).nat_add(m).nat_add(n.nat_mul(k)));
        // `n * k` is not a bare label: its coefficient is `n`, not 1.
        let nk2 = n.nat_mul(k);
        let _: Poly<_, _> = nk2;
        assert_eq!(format!("{nk2:?}"), "Poly(15)");
        assert_eq!(nk2.value(), 15);
    }
}

#[test]
#[entype]
fn comparisons_cross_contexts() {
    let n = entype!({ 3 });
    {
        let k = entype!({ 0 });
        let c = n.cmp(n.nat_add(k));
        let _: AtMost = c;
        assert_eq!(c.get(), core::cmp::Ordering::Equal);
        let _: Less = n.cmp(k.nat_add(n).nat_add(U1::default()));
        let _ = U1::default().cmp(k.nat_add(U3::default()));
    }
}

#[test]
#[entype]
fn sums_products_and_constants_of_three_contexts() {
    let a = entype!({ 2 });
    {
        let b = entype!({ 3 });
        {
            let c = entype!({ 5 });

            // Sums: one type in any order.
            let abc = a.nat_add(b).nat_add(c);
            same_type(abc, c.nat_add(b).nat_add(a));
            same_type(abc, b.nat_add(c.nat_add(a)));
            same_type(abc, a.nat_add(c).nat_add(b));
            assert_eq!(abc.value(), 10);

            // Products, and their sums.
            same_type(a.nat_mul(b).nat_mul(c), c.nat_mul(a.nat_mul(b)));
            same_type(a.nat_mul(b).nat_mul(c), b.nat_mul(c).nat_mul(a));
            let ab_bc = a.nat_add(b).nat_mul(b.nat_add(c));
            same_type(
                ab_bc,
                a.nat_mul(b)
                    .nat_add(a.nat_mul(c))
                    .nat_add(b.nat_mul(b))
                    .nat_add(b.nat_mul(c)),
            );
            same_type(ab_bc, c.nat_add(b).nat_mul(b.nat_add(a)));
            assert_eq!(ab_bc.value(), (2 + 3) * (3 + 5));
            let squared = a.nat_add(c).nat_mul(a.nat_add(c));
            same_type(
                squared,
                c.nat_mul(c)
                    .nat_add(U2::default().nat_mul(a).nat_mul(c))
                    .nat_add(a.nat_mul(a)),
            );

            // Constants.
            let with3 = a.nat_add(U3::default()).nat_add(b.nat_add(U2::default()));
            same_type(with3, U5::default().nat_add(b).nat_add(a));
            same_type(with3.nat_sub(U5::default()), b.nat_add(a));
            same_type(with3.nat_sub(b), a.nat_add(U5::default()));
            same_type(
                U4::default().nat_mul(c).nat_add(a),
                c.nat_add(a).nat_add(c.nat_mul(U3::default())),
            );
            assert_eq!(with3.value(), 10);

            // Back to the lower contexts, one label at a time.
            same_type(abc.nat_sub(c), a.nat_add(b));
            same_type(abc.nat_sub(c).nat_sub(b), a);
            same_type(abc.nat_sub(b).nat_sub(a), c);
            same_type(
                ab_bc.nat_sub(b.nat_mul(c)).nat_sub(a.nat_mul(c)),
                a.nat_add(b).nat_mul(b),
            );
        }
    }
}

#[test]
#[entype]
fn a_number_of_a_lower_context_is_a_coefficient() {
    let n = entype!({ 4 });
    {
        let k = entype!({ 3 });
        // `n * k - k` would be `(n - 1) * k`, which is not proven, since `n`
        // may be 0. But `(n + 1) * k - k` is `n * k`.
        let p = n.nat_add(U1::default()).nat_mul(k);
        same_type(p.nat_sub(k), n.nat_mul(k));
        assert_eq!(p.nat_sub(k).value(), 12);
        same_type(n.nat_mul(k).nat_sub(n.nat_mul(k)), U0::default());
    }
}

#[test]
#[entype]
fn substitution_across_contexts() {
    use entype::scope::if_equal;
    let n = entype!({ 3 });
    let m = entype!({ 3 });
    {
        let k = entype!({ 3 });
        let nk = n.nat_add(k);
        // Replacing the higher label by a lower number: `n + n`, lower again.
        let doubled = if_equal(n, k, |rw| rw.number(nk)).unwrap();
        same_type(doubled, n.nat_add(n));
        assert_eq!(doubled.value(), 6);
        // Replacing a lower label inside a higher number: `m + k`.
        let swapped = if_equal(m, n, |rw| rw.number(nk)).unwrap();
        same_type(swapped, m.nat_add(k));
        // A label of the higher context, replaced in a lower number, which
        // has none: the number is unchanged.
        let same = if_equal(n, k, |rw| rw.number(m.nat_add(U1::default()))).unwrap();
        same_type(same, m.nat_add(U1::default()));
        // And a lower label replaced by a higher number.
        let inner = if_equal(k, n, |rw| rw.number(n.nat_mul(m))).unwrap();
        same_type(inner, k.nat_mul(m));
        assert_eq!(inner.value(), 9);
    }
}

#[test]
#[entype]
fn ten_contexts() {
    // More than the eight levels that nested contexts once had: each block
    // inside the one before.
    let x1 = entype!({ 1 });
    {
        let x2 = entype!({ 2 });
        {
            let x3 = entype!({ 3 });
            {
                let x4 = entype!({ 4 });
                {
                    let x5 = entype!({ 5 });
                    {
                        let x6 = entype!({ 6 });
                        {
                            let x7 = entype!({ 7 });
                            {
                                let x8 = entype!({ 8 });
                                {
                                    let x9 = entype!({ 9 });
                                    {
                                        let x10 = entype!({ 10 });
                                        let up = x1
                                            .nat_add(x2)
                                            .nat_add(x3)
                                            .nat_add(x4)
                                            .nat_add(x5)
                                            .nat_add(x6)
                                            .nat_add(x7)
                                            .nat_add(x8)
                                            .nat_add(x9)
                                            .nat_add(x10);
                                        let down = x10
                                            .nat_add(x9)
                                            .nat_add(x8)
                                            .nat_add(x7)
                                            .nat_add(x6)
                                            .nat_add(x5)
                                            .nat_add(x4)
                                            .nat_add(x3)
                                            .nat_add(x2)
                                            .nat_add(x1);
                                        same_type(up, down);
                                        assert_eq!(up.value(), 55);
                                        // The lowest number meets the highest
                                        // directly, and comes back out.
                                        same_type(x1.nat_add(x10).nat_sub(x10), x1);
                                        let back = up
                                            .nat_sub(x10)
                                            .nat_sub(x9)
                                            .nat_sub(x8)
                                            .nat_sub(x7)
                                            .nat_sub(x6);
                                        same_type(
                                            back,
                                            x5.nat_add(x4).nat_add(x3).nat_add(x2).nat_add(x1),
                                        );
                                        same_type(
                                            back.nat_sub(x5).nat_sub(x4).nat_sub(x3).nat_sub(x2),
                                            x1,
                                        );
                                        same_type(x10.nat_mul(x1), x1.nat_mul(x10));
                                        same_type(
                                            x1.nat_mul(x10).nat_sub(x1.nat_mul(x10)),
                                            U0::default(),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The key of a label's context.
fn key_of<C: Context, F>(_: Poly<C, F>) -> PhantomData<C::Key> {
    PhantomData
}

/// Checks that `deeper` is `After<key>`.
fn after<K>(_key: PhantomData<K>, _deeper: PhantomData<After<K>>) {}

/// Checks that `key` is the root key, which a function has when its
/// parameters all have primitive types and its `#[entype(..)]` arguments name
/// no label of its own.
fn is_root(_key: PhantomData<entype::scope::__private::RootKey>) {}

/// Checks that `key` is the key of a place, which every other function has.
fn is_site<D>(_key: PhantomData<entype::scope::__private::SiteKey<D>>) {}

/// Parameters of primitive types hold no labels, so this function shares the
/// root key.
#[entype]
fn primitive_parameters(
    v: usize,
    flag: bool,
    name: &str,
    bytes: &[u8],
    pair: (u32, char),
    raw: *const i64,
) -> usize {
    let n = entype!(v);
    is_root(key_of(n));
    let _ = (flag, name, bytes, pair, raw);
    n.value()
}

struct Words(Vec<String>);

/// A parameter of another type may bring labels in, so this function gets
/// the key of its place.
#[entype]
fn other_parameters(v: usize, words: &Words) -> usize {
    let n = entype!(v + words.0.len());
    is_site(key_of(n));
    n.value()
}

/// So does a generic parameter.
#[entype]
fn generic_parameter<T>(v: usize, _t: T) -> usize {
    let n = entype!(v);
    is_site(key_of(n));
    n.value()
}

impl Words {
    /// A receiver's type is `Self`, which may hold labels.
    #[entype]
    fn count(&self) -> usize {
        let n = entype!(self.0.len());
        is_site(key_of(n));
        n.value()
    }
}

#[test]
fn a_function_shares_the_root_key_only_with_primitive_parameters() {
    assert_eq!(
        primitive_parameters(3, true, "x", &[1], (2, 'c'), core::ptr::null()),
        3
    );
    let words = Words(vec![String::new()]);
    assert_eq!(other_parameters(1, &words), 2);
    assert_eq!(generic_parameter(4, 'x'), 4);
    assert_eq!(words.count(), 1);
}

#[test]
#[entype]
fn a_block_has_the_key_of_the_block_around_it_one_level_deeper() {
    let n = entype!({ 1 });
    is_root(key_of(n));
    for i in 0..2 {
        let k = entype!(i);
        after(key_of(n), key_of(k));
        let sum = {
            let j = entype!({ 3 });
            after(key_of(k), key_of(j));
            same_type(n.nat_add(k).nat_add(j), j.nat_add(k).nat_add(n));
            n.nat_add(k).nat_add(j).value()
        };
        assert_eq!(sum, 4 + i);
    }
    // Blocks with no labels do not count: this one is one level deeper than
    // the function's.
    {
        {
            let k = entype!({ 2 });
            after(key_of(n), key_of(k));
        }
    }
}

/// A generic callee cannot name its caller's key, so each operation that mixes
/// the caller's labels with its own is a bound, for its own context with any
/// lifetime.
mod generic {
    use super::*;

    /// Written above `widen`, so its context has the smaller key.
    #[entype]
    fn low_caller() -> usize {
        let n = entype!({ 3 });
        widen(n, 2)
    }

    #[entype(N + K)]
    fn widen<N>(n: N, extra: usize) -> usize {
        let k = entype!(K @ extra);
        n.nat_add(k).value()
    }

    #[test]
    #[entype]
    fn a_generic_callee_mixes_its_labels_with_the_callers() {
        assert_eq!(low_caller(), 5);
        // Written below `widen`: the caller's context is the higher one here,
        // and a block in it higher still.
        let m = entype!({ 4 });
        assert_eq!(widen(m, 2), 6);
        {
            let k = entype!({ 1 });
            assert_eq!(widen(k, 2), 3);
        }
    }
}

#[cfg(feature = "alloc")]
mod user_types {
    use super::same_type;
    use entype::algebra::{Diff, NatAdd, NatSub, Sum, Z};
    use entype::array::Array;
    use entype::entype;
    use entype::iter::{FixedIterator, range};
    use entype::nat::Nat;

    /// A type of the user's, parametrized by a number.
    struct Graph<N: Nat> {
        weight: Array<N, u32>,
    }

    fn update<N: Nat>(g: &mut Graph<N>, row: &Array<N, u32>) {
        for (w, r) in g.weight.iter_mut().zip(row.iter()) {
            *w += r;
        }
    }

    /// Generic code states the identity as a bound; the caller's types prove
    /// it.
    fn update_generic<N, K: Nat>(g: &mut Graph<N>, _k: K, row: &Array<Diff<Sum<N, K>, K>, u32>)
    where
        N: Nat + NatAdd<K>,
        Sum<N, K>: NatSub<K, Output = N>,
    {
        update(g, row);
    }

    #[test]
    #[entype]
    fn a_lower_struct_meets_higher_arrays_with_no_conversion() {
        let n = entype!({ 3 });
        let mut g = Graph {
            weight: range(Z, n).map(|_| 0).collect(),
        };
        for extra in [1usize, 2] {
            // A new context each time round; its labels stay in the round.
            let k = entype!(extra);
            let buf: Array<_, u32> = range(Z, n.nat_add(k)).map(|i| i as u32 + 1).collect();
            // `n <= n + k` by the types: the head has length `n`, the lower
            // type, and the tail length `k`.
            let (head, tail) = buf.into_split_at(n);
            same_type(head.dim(), n);
            same_type(tail.dim(), k);
            update(&mut g, &head);
            update_generic(&mut g, k, &head);
        }
        assert_eq!(*g.weight, [4, 8, 12]);
    }

    #[test]
    #[entype]
    fn a_value_typed_by_lower_labels_leaves_the_block() {
        let n = entype!({ 2 });
        let head = {
            let k = entype!({ 3 });
            let buf: Array<_, u32> = range(Z, k.nat_add(n)).map(|i| i as u32).collect();
            buf.into_split_at(n).0
        };
        same_type(head.dim(), n);
        assert_eq!(*head, [0, 1]);
    }

    #[test]
    #[entype]
    fn a_rewrite_casts_an_array_across_contexts() {
        use entype::scope::if_equal;
        let n = entype!({ 2 });
        {
            let k = entype!({ 2 });
            let a: Array<_, u32> = range(Z, n.nat_add(k)).map(|i| i as u32).collect();
            // With `k` replaced by `n`, the length `n + k` is `2 * n`, lower.
            let b = if_equal(n, k, |rw| rw.array(a)).unwrap();
            same_type(b.dim(), n.nat_add(n));
            assert_eq!(*b, [0, 1, 2, 3]);
        }
    }
}
