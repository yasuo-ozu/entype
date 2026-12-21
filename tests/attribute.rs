//! `#[entype]` and `entype!`: each block of a function that binds labels is a
//! context of its own, made anew each time it runs, and its labels combine
//! with those of the blocks around it.
//!
//! This file forbids `unsafe_code`, so the attribute's expansion must not need
//! it.
#![cfg(feature = "macros")]
#![forbid(unsafe_code)]

use core::marker::PhantomData;
#[cfg(feature = "alloc")]
use entype::algebra::Z;
use entype::algebra::{NatAdd, NatMax, NatMin, NatMul, NatSub, U1, U2, U3, U4, U5};
use entype::entype;
use entype::iter::FixedIterator;
#[cfg(feature = "alloc")]
use entype::iter::{IntoFixedIterator, range};
use entype::nat::Nat;
use entype::poly::Poly;
use entype::scope::__private::site::{End, S7, S15};
use entype::scope::__private::{RootKey, SiteKey};
// What these tests read a label's key through: hidden, since code does not
// name it.
use entype::scope::__private::Context;

fn same_type<T>(_: T, _: T) {}

#[entype]
fn area(r: usize, c: usize) -> usize {
    let rows = entype!(r);
    let cols = entype!(c);
    same_type(rows.nat_add(cols), cols.nat_add(rows));
    rows.nat_mul(cols).value()
}

#[test]
fn a_function_binds_labels() {
    assert_eq!(area(2, 3), 6);
    assert_eq!(area(4, 5), 20);
}

/// A label per round of a loop, which meets the function's labels: `n + k`
/// has a type of its own each round, and `(n + k) - k` is `n` again.
#[entype]
fn rounds(a: usize, lens: &[usize]) -> usize {
    let n = entype!(a);
    let mut total = 0;
    for &len in lens {
        let k = entype!(len);
        same_type(n.nat_add(k).nat_sub(k), n);
        same_type(n.nat_add(k), k.nat_add(n));
        total += n.nat_add(k).value();
    }
    total
}

#[test]
fn a_block_in_a_loop_is_a_context_per_round() {
    assert_eq!(rounds(2, &[1, 3]), 3 + 5);
}

/// A block that is an expression, in an expression.
#[entype]
fn expression_blocks(a: usize, lens: &[usize]) -> usize {
    let n = entype!(a);
    let mut acc = 0;
    for &len in lens {
        acc += {
            let k = entype!(len);
            n.nat_mul(k).value()
        };
    }
    acc + {
        let k = entype!({ 1 });
        k.nat_add(n).value()
    }
}

#[test]
fn an_expression_block_is_a_context() {
    assert_eq!(expression_blocks(3, &[1, 2]), 3 + 6 + 4);
}

/// Three levels: each block's labels meet those of the blocks around it, in
/// any order.
#[entype]
fn three_levels(x: usize, y: usize, z: usize) -> usize {
    let a = entype!(x);
    let mut total = 0;
    for _ in 0..2 {
        let b = entype!(y);
        {
            let c = entype!(z);
            let abc = a.nat_add(b).nat_add(c);
            same_type(abc, c.nat_add(b).nat_add(a));
            same_type(abc.nat_sub(c), b.nat_add(a));
            same_type(abc.nat_sub(c).nat_sub(b), a);
            same_type(a.nat_mul(c), c.nat_mul(a));
            total += abc.value();
        }
    }
    total
}

#[test]
fn blocks_nest() {
    assert_eq!(three_levels(1, 2, 3), 12);
}

/// Labels of a closure's body: a context each time it is called.
#[entype]
fn closures(a: usize) -> usize {
    let n = entype!(a);
    let f = |x: usize| {
        let k = entype!(x);
        n.nat_add(k).nat_sub(n).value()
    };
    f(2) + f(5)
}

#[test]
fn a_closure_body_is_a_context() {
    assert_eq!(closures(3), 7);
}

/// What a `let` takes: a type, `mut`, an unused name, other statements in
/// between, attributes, and the value naming what the pattern binds.
#[entype]
fn patterns(v: usize) -> usize {
    // Clippy sees these statements as written, and `: _` is what is tested.
    #![allow(unused_assignments, clippy::let_with_type_underscore)]
    let n: _ = entype!(v);
    #[allow(unused_mut)]
    let mut m: _ = entype!(v + 1);
    m = m.nat_add(n).nat_sub(n);
    let _unused = entype!({ 0 });
    let v = entype!(v); // the value is the parameter `v`
    let iter = 4usize;
    let i = entype!(iter); // a variable named `iter`
    let j = entype!(iter + 1);
    let k = entype::entype!({ 2 });
    n.nat_mul(m).value() + v.value() + i.value() + j.value() + k.value()
}

#[test]
fn patterns_and_values() {
    assert_eq!(patterns(2), 6 + 2 + 4 + 5 + 2);
}

/// `entype!(iter EXPR)` labels the length of an iterator.
#[cfg(feature = "alloc")]
#[entype]
fn lengths(words: Vec<&str>) -> usize {
    use entype::array::Array;
    let words = entype!(iter words);
    let n = words.count();
    let weights: Array<_, usize> = range(Z, n).map(|i| i + 1).collect();
    // An iterator that starts with `(` goes in a block: `iter(..)` would be
    // a call of a function named `iter`.
    let squares = entype!(iter { (1..4).map(|x| x * x) });
    let more = entype!(iter & [10, 20]);
    let total = squares.into_iter().sum::<usize>() + more.into_iter().sum::<usize>();
    words
        .zip_exact(weights.into_fixed_iter())
        .map(|(w, k)| w.len() * k)
        .into_iter()
        .sum::<usize>()
        + total
}

#[cfg(feature = "alloc")]
#[test]
fn iter_labels_a_length() {
    assert_eq!(lengths(vec!["a", "bb", "ccc"]), 1 + 4 + 9 + 14 + 30);
}

/// A value can return early with `?`.
#[entype]
fn parse(s: &str) -> Option<usize> {
    let n = entype!(s.parse::<usize>().ok()?);
    Some(n.nat_add(n).value())
}

#[test]
fn a_value_may_return_early() {
    assert_eq!(parse("4"), Some(8));
    assert_eq!(parse("x"), None);
}

/// Locals with the names the expansion uses, and one named `entype`, are the
/// user's own.
#[entype]
#[allow(clippy::let_and_return)]
fn hidden_locals(entype: usize) -> usize {
    let __entype_binder = 1;
    let __entype_value = 2;
    let __entype_tie = 3;
    let n = entype!(entype);
    n.value() + entype + __entype_binder + __entype_value + __entype_tie
}

#[test]
fn the_locals_of_the_expansion_are_hidden() {
    assert_eq!(hidden_locals(5), 5 + 5 + 6);
}

/// A nested function with a `#[entype]` of its own has a key of its own.
#[entype]
fn outer(v: usize) -> usize {
    #[entype]
    fn inner(v: usize) -> usize {
        let k = entype!(v);
        k.nat_mul(k).value()
    }
    let n = entype!(v);
    n.value() + inner(v)
}

#[test]
fn a_nested_function_with_its_own_attribute() {
    assert_eq!(outer(3), 3 + 9);
}

struct Grid {
    rows: usize,
}

impl Grid {
    #[entype]
    fn cells(&self, cols: usize) -> usize {
        let r = entype!(self.rows);
        let c = entype!(cols);
        r.nat_mul(c).value()
    }
}

#[test]
fn a_method() {
    assert_eq!(Grid { rows: 2 }.cells(3), 6);
}

/// A caller written above `widen`: its key is the smaller one.
#[entype]
fn early_caller() -> usize {
    let n = entype!({ 4 });
    widen(n, 1)
}

/// Generic over the caller's number: adding a label of its own needs the
/// order of the two keys, which only the caller's type settles, so the
/// function states the operation in the attribute's arguments, naming its
/// label where `entype!` makes it.
#[entype(N + K)]
fn widen<N>(n: N, extra: usize) -> usize {
    let k = entype!(K @ extra);
    n.nat_add(k).value()
}

/// Its own label twice: their sum is worked out first, in its own context,
/// and one bound covers the mixed sum. `K + K` alone needs no bound.
#[entype(N + (K + K))]
fn twice<N>(n: N, extra: usize) -> usize {
    let k = entype!(K @ extra);
    n.nat_add(k.nat_add(k)).value()
}

/// The same added one at a time: a bound on the result of the first sum, and
/// back to the caller's value by subtracting it again. The two expressions
/// share `N + K`, which is one bound.
#[entype(N + K + K, N + K - K)]
fn one_at_a_time<N>(n: N, extra: usize) -> usize {
    let k = entype!(K @ extra);
    let back = n.nat_add(k).nat_sub(k);
    n.nat_add(k).nat_add(k).value() + back.value()
}

/// A product and a sum with the caller's number, with two of its own
/// labels: a bound each.
#[entype(N * J, N + K)]
fn mixed<N>(n: N, extra: usize) -> usize {
    let k = entype!(K @ extra);
    let j = entype!(J @ extra + 1);
    n.nat_mul(j).value() + n.nat_add(k).value()
}

/// Two of the caller's numbers: they meet under an ordinary bound.
fn sum_of_two<N: NatAdd<M>, M: Nat>(a: N, b: M) -> usize {
    a.nat_add(b).value()
}

#[entype]
#[test]
fn a_generic_function_mixes_its_labels_with_the_callers() {
    let n = entype!({ 3 });
    let m = entype!({ 4 });
    assert_eq!(sum_of_two(n, m), 7);
    assert_eq!(widen(n, 2), 5);
    assert_eq!(twice(n, 2), 7);
    assert_eq!(one_at_a_time(n, 2), 7 + 3);
    assert_eq!(mixed(n, 2), 3 * 3 + 5);
    // A static number for the caller's.
    assert_eq!(widen(entype::algebra::U3::default(), 2), 5);
    assert_eq!(one_at_a_time(entype::algebra::U3::default(), 2), 7 + 3);
    // A caller written above the callees, the smaller key.
    assert_eq!(early_caller(), 5);
    // A label of a block inside the caller, one level deeper.
    for extra in [1, 2] {
        let k = entype!(extra);
        assert_eq!(widen(k, 1), extra + 1);
    }
}

/// A label of a block in a loop, one level below the body's, named as one of
/// the body's is: each round has a context of its own, and the bound holds
/// for every round.
#[entype(N + Base, (N + R) * R)]
fn widen_by_rounds<N>(n: N, xs: &[usize]) -> usize {
    let base = entype!(Base @ xs.len());
    let mut t = n.nat_add(base).value();
    for &x in xs {
        let r = entype!(R @ x);
        t += n.nat_add(r).nat_mul(r).value();
    }
    t
}

/// Labels made in a tuple and in `Some(..)`, named where they are made: the
/// patterns that take them have nothing to do with the names.
#[entype(N + A, N + B)]
fn from_patterns<N>(n: N, x: usize, y: usize) -> usize {
    let (c, a) = (1usize, entype!(A @ x));
    let Some(b) = Some(entype!(B @ y)) else {
        return 0;
    };
    n.nat_add(a).value() + n.nat_add(b).value() + c
}

#[entype]
#[test]
fn labels_named_in_blocks_and_patterns() {
    let n = entype!({ 5 });
    assert_eq!(widen_by_rounds(n, &[1, 2]), (5 + 2) + 6 + 7 * 2);
    assert_eq!(from_patterns(n, 1, 2), 6 + 7 + 1);
    let three = entype::algebra::U3::default();
    assert_eq!(widen_by_rounds(three, &[1]), (3 + 1) + 4);
    assert_eq!(from_patterns(three, 1, 2), 4 + 5 + 1);
}

/// Generic over its caller's number, and passes its own labels on to
/// `widen`: two functions that name their labels have the keys of two
/// places.
#[entype(N + K)]
fn widen_both<N>(m: N, v: usize) -> usize {
    let k = entype!(K @ v);
    let inner = {
        let j = entype!(v + 1);
        widen(j, 1) + j.nat_add(k).value()
    };
    m.nat_add(k).value() + widen(k, 2) + inner
}

#[entype]
#[test]
fn labels_of_a_function_that_names_its_labels_combine_with_any_others() {
    let n = entype!({ 3 });
    assert_eq!(widen_both(n, 2), 5 + 4 + (4 + 5));
}

/// Adds two numbers: a generic function of the plain kind, with no labels of
/// its own.
fn add_two<A: NatAdd<B>, B: Nat>(a: A, b: B) -> usize {
    a.nat_add(b).value()
}

/// A label made in a call's argument, which no variable takes: the name
/// `entype!` gives it is all the attribute's arguments need.
#[entype(N + K)]
fn named_in_a_call<N: Nat>(n: N, v: usize) -> usize {
    add_two(n, entype!(K @ v))
}

/// Labels made in a tuple and in a struct literal, then moved to other
/// variables and read through fields: the names stay with the labels.
#[entype(N + A, N + B)]
fn named_in_a_tuple_and_a_field<N: Nat>(n: N, v: usize) -> usize {
    let pair = (entype!(A @ v), 1usize);
    let fields = Pair {
        a: 2usize,
        b: entype!(B @ v + 1),
    };
    let moved = pair;
    n.nat_add(moved.0).value() + n.nat_add(fields.b).value() + moved.1 + fields.a
}

/// Labels of a nested block and of a closure's body, a level below the
/// body's: one expression may mix labels of blocks that nest.
#[entype(N + A, (N + A) * B, N + C)]
fn named_in_nested_blocks<N: Nat>(n: N, v: usize) -> usize {
    let a = entype!(A @ v);
    let inner = {
        let b = entype!(B @ v + 1);
        n.nat_add(a).nat_mul(b).value()
    };
    let per_call = |w: usize| {
        let c = entype!(C @ w);
        n.nat_add(c).value()
    };
    inner + per_call(1) + per_call(2)
}

/// `entype!(NAME @ iter ..)` names the label of the iterator's length, which
/// `count` gives.
#[entype(N + K)]
fn named_iterator<N: Nat>(n: N, xs: &[u8]) -> usize {
    let it = entype!(K @ iter xs.iter());
    let k = it.count();
    n.nat_add(k).value() + it.map(|x| usize::from(*x)).into_iter().sum::<usize>()
}

/// Longer expressions: `*`, `-`, `max`, `min`, an integer and a second
/// caller's number. Each operation that names a type parameter is a bound;
/// `A * A`, of labels alone, needs none.
#[entype((N + A) * M + 1, (N + A) * A - A * A, max(N + A, A), min(N + A, A))]
fn chains<N: Nat, M: Nat>(n: N, m: M, v: usize) -> [usize; 4] {
    let a = entype!(A @ v);
    [
        n.nat_add(a).nat_mul(m).nat_add(U1::default()).value(),
        n.nat_add(a).nat_mul(a).nat_sub(a.nat_mul(a)).value(),
        n.nat_add(a).max(a).value(),
        n.nat_add(a).min(a).value(),
    ]
}

/// `max` of the caller's number and an integer: the types order the two only
/// when the caller's number is static.
#[entype(max(N, 3) + A)]
fn at_least_three<N: Nat>(n: N, v: usize) -> usize {
    let a = entype!(A @ v);
    n.max(U3::default()).nat_add(a).value()
}

/// The caller's labels, of its body and of a block in a loop, and static
/// numbers, meet the labels of the functions above, which have keys of
/// their own.
#[entype]
fn calls_the_named(v: usize, xs: &[u8]) -> usize {
    let n = entype!(v);
    let m = entype!(v + 1);
    let mut t = named_in_a_call(n, 2) + named_in_a_tuple_and_a_field(n, 2);
    t += named_in_nested_blocks(n, 2) + named_iterator(n, xs);
    for &x in xs {
        let k = entype!(usize::from(x));
        t += named_in_a_call(k, 1) + chains(k, m, 1)[0];
    }
    t + chains(n, m, 2).iter().sum::<usize>() + at_least_three(U2::default(), v)
}

#[test]
fn labels_named_where_entype_makes_them() {
    assert_eq!(named_in_a_call(U5::default(), 2), 7);
    assert_eq!(
        named_in_a_tuple_and_a_field(U5::default(), 2),
        7 + 8 + 1 + 2
    );
    assert_eq!(named_in_nested_blocks(U1::default(), 2), 3 * 3 + 2 + 3);
    assert_eq!(named_iterator(U2::default(), &[4, 5]), 4 + 9);
    // n = 3, m = 4, a = 2: (3 + 2) * 4 + 1, (3 + 2) * 2 - 2 * 2, max, min.
    assert_eq!(chains(U3::default(), U4::default(), 2), [21, 6, 5, 2]);
    assert_eq!(at_least_three(U5::default(), 1), 5 + 1);
    assert_eq!(at_least_three(U2::default(), 1), 3 + 1);
    // n = 3, m = 4; the rounds' labels are 1 and 2.
    let rounds = (1 + 1) + ((1 + 1) * 4 + 1) + (2 + 1) + ((2 + 1) * 4 + 1);
    let n_chains = ((3 + 2) * 4 + 1) + (3 * 2) + 5 + 2;
    assert_eq!(
        calls_the_named(3, &[1, 2]),
        5 + (5 + 6 + 1 + 2) + ((3 + 2) * 3 + 4 + 5) + (5 + 3) + rounds + n_chains + (3 + 3)
    );
}

/// `let _ = entype!(v);` makes a label and drops it, as `let _ = v;` would.
#[entype]
fn a_label_dropped(v: usize) -> usize {
    let _ = entype!(v);
    let n = entype!(v + 1);
    n.value()
}

#[test]
fn a_wildcard_pattern_drops_the_label() {
    assert_eq!(a_label_dropped(2), 3);
}

/// `entype` as another crate would see it, at another path.
mod reexport {
    pub use ::entype as numbers;
}

/// `entype = PATH`: the expansion names the crate at that path.
#[entype(entype = crate::reexport::numbers)]
fn at_another_path(v: usize, words: &[String]) -> usize {
    let n = entype!(v);
    let m = entype!(words.len());
    n.nat_add(m).value()
}

#[test]
fn the_crate_may_be_at_another_path() {
    assert_eq!(at_another_path(2, &["a".into(), "b".into()]), 4);
}

/// The key of a label's context.
fn key_of<C: Context, F>(_: &Poly<C, F>) -> PhantomData<C::Key> {
    PhantomData
}

/// Whether a label is one of a context with the key `RootKey`.
fn is_root(_: PhantomData<RootKey>) {}

/// `root_key`: the root key, though a parameter's type is not primitive.
#[entype(root_key)]
fn forced_root(words: &[String]) -> usize {
    let n = entype!(words.len());
    is_root(key_of(&n));
    n.value()
}

#[test]
fn root_key_skips_the_parameters() {
    assert_eq!(forced_root(&["a".into()]), 1);
}

/// Whether a label is one of a context with the key of `id = 7`.
fn has_id_seven(_: PhantomData<SiteKey<S15<S7<End>>>>) {}

/// `id = N`: the key is made from `N`, not from the place, and the function
/// still mixes its labels with a caller's, as with the key of its place.
#[entype(id = 7, N + K)]
fn with_id<N>(n: N, extra: usize) -> usize {
    let k = entype!(K @ extra);
    has_id_seven(key_of(&k));
    n.nat_add(k).value()
}

#[entype]
fn calls_with_id(v: usize) -> usize {
    let n = entype!(v);
    with_id(n, 2)
}

#[test]
fn an_id_gives_the_key() {
    assert_eq!(calls_with_id(3), 5);
}

/// A nested function with `#[entype(..)]` is left to that attribute.
#[entype]
fn outer_with_args(v: usize) -> usize {
    #[entype(id = 7)]
    fn inner(v: usize) -> usize {
        let k = entype!(v);
        has_id_seven(key_of(&k));
        k.value()
    }
    let n = entype!(v);
    n.value() + inner(v)
}

#[test]
fn a_nested_function_with_arguments() {
    assert_eq!(outer_with_args(3), 6);
}

/// The functions one `macro_rules!` body writes share the place of their
/// attribute, so its key. `widen_by_two` passes its own label to
/// `widen_by_one`, which mixes it with one of its own: that needs two keys,
/// which `id` gives.
macro_rules! widen_by {
    ($name:ident, $id:literal, |$k:ident| $more:expr) => {
        #[entype(id = $id, N + K)]
        fn $name<N>(n: N, extra: usize) -> usize {
            let $k = entype!(K @ extra);
            n.nat_add($k).value() + $more
        }
    };
}

widen_by!(widen_by_one, 1, |k| k.value());
widen_by!(widen_by_two, 2, |k| widen_by_one(k, 1));

#[entype]
fn calls_widen_by_two(v: usize) -> usize {
    let m = entype!(v);
    widen_by_two(m, 2)
}

#[test]
fn ids_tell_apart_the_functions_of_one_macro() {
    // 3 + 2, then the 2 passed on: 2 + 1, and 1 again.
    assert_eq!(calls_widen_by_two(3), 5 + 3 + 1);
}

/// A macro of another crate named `entype!`, called by its path: it is not
/// `entype::entype!`, and the attribute leaves it alone.
mod other {
    macro_rules! entype_like {
        ($v:expr) => {
            $v + 1
        };
    }
    pub(crate) use entype_like as entype;
}

#[entype]
fn calls_another_entype_macro(v: usize) -> usize {
    let n = entype!(v);
    other::entype!(n.value())
}

#[test]
fn another_macro_named_entype_is_left_alone() {
    assert_eq!(calls_another_entype_macro(2), 3);
}

/// Calls a function and keeps its tag, to check what runs in which order.
fn logged(log: &mut Vec<&'static str>, tag: &'static str, v: usize) -> usize {
    log.push(tag);
    v
}

/// A struct with fields of any type, for labels in struct literals.
struct Pair<A, B> {
    a: A,
    b: B,
}

/// `entype!` as an element of a tuple, bound through a pattern that takes it
/// apart: what comes before it runs before it.
#[entype]
fn in_a_tuple(v: usize, log: &mut Vec<&'static str>) -> usize {
    let (x, a) = (logged(log, "x", 1), entype!(logged(log, "a", v)));
    let (b, y) = (entype!(logged(log, "b", v)), logged(log, "y", 2));
    a.value() + x + b.value() + y
}

#[test]
fn a_tuple_takes_labels_in_the_order_written() {
    let mut log = Vec::new();
    assert_eq!(in_a_tuple(3, &mut log), 3 + 1 + 3 + 2);
    assert_eq!(log, ["x", "a", "b", "y"]);
}

/// A struct literal's fields run in the order written, whatever the order of
/// the struct's own fields; nested values too.
#[entype]
fn in_a_struct(v: usize, w: usize, log: &mut Vec<&'static str>) -> usize {
    let Pair { a, b } = Pair {
        b: logged(log, "b", 1),
        a: entype!(logged(log, "a", v)),
    };
    let (x, (c, [y], d)) = (
        logged(log, "x", 2),
        (
            entype!(logged(log, "c", w)),
            [logged(log, "y", 3)],
            entype!(logged(log, "d", v)),
        ),
    );
    a.value() + b + x + c.value() + y + d.value()
}

#[test]
fn struct_literals_and_nested_values_take_labels() {
    let mut log = Vec::new();
    assert_eq!(in_a_struct(3, 5, &mut log), 3 + 1 + 2 + 5 + 3 + 3);
    assert_eq!(log, ["b", "a", "x", "c", "y", "d"]);
}

/// Two `entype!` calls of one value bind two labels, which combine as any two
/// do; with a label from outside too.
#[entype]
fn labels_of_one_tuple_combine(v: usize, w: usize) -> usize {
    let n = entype!(v);
    let (a, b) = (entype!(w), entype!(v));
    same_type(a.nat_add(b), b.nat_add(a));
    same_type(n.nat_add(a).nat_sub(a), n);
    let p = Pair {
        a: entype!(w),
        b: n,
    };
    p.a.nat_add(p.b).value() + a.nat_mul(b).value()
}

#[test]
fn labels_of_one_value_combine() {
    assert_eq!(labels_of_one_tuple_combine(2, 3), 3 + 2 + 6);
}

/// Arguments of a call (a function, a tuple struct, a variant) and of a
/// method called on a name, in a `let`, an assignment, a statement and the
/// block's last expression; `entype!(iter ..)` too.
#[entype]
#[allow(clippy::vec_init_then_push)] // the `push` is one of the cases
fn in_arguments(v: usize, words: &[&str]) -> usize {
    let n = entype!(v);
    let s = Some(entype!(v));
    let w = Wrapper(entype!(v + 1));
    let k = core::convert::identity(entype!(iter words.iter()));
    let mut total = s.map_or(0, |a| a.value()) + w.0.value() + k.count().value();
    total += n.nat_add(entype!({ 1 })).value();
    let mut seen = Vec::new();
    seen.push(entype!(total));
    let twice = n.nat_mul(entype!({ 2 })).value();
    total + seen[0].value() + twice
}

struct Wrapper<T>(T);

#[test]
fn arguments_of_calls_and_methods_take_labels() {
    assert_eq!(
        in_arguments(3, &["a", "b"]),
        (3 + 4 + 2 + (3 + 1)) * 2 + 3 * 2
    );
}

/// `let .. else`, with a label in its value.
#[entype]
fn in_let_else(v: Option<usize>) -> usize {
    let Some(n) = v else { return 0 };
    let Some(a) = Some(entype!(n)) else { return 0 };
    a.value()
}

#[test]
fn let_else_takes_a_label() {
    assert_eq!(in_let_else(Some(4)), 4);
    assert_eq!(in_let_else(None), 0);
}

/// A statement in a loop's block binds labels of that round, which meet the
/// function's.
#[entype]
fn in_a_round(v: usize, xs: &[usize]) -> usize {
    let n = entype!(v);
    let mut total = 0;
    for &x in xs {
        let (k, one) = (entype!(x), 1);
        total += n.nat_add(k).value() + one;
    }
    total
}

#[test]
fn a_round_takes_labels_in_a_tuple() {
    assert_eq!(in_a_round(3, &[1, 2]), (3 + 1 + 1) + (3 + 2 + 1));
}

/// An array of one `entype!` call, or of copies of one (`[entype!(v); 3]`), and
/// a struct literal that writes every field: what fits a label of its own.
#[entype]
fn one_label_in_an_array(v: usize) -> usize {
    let [a] = [entype!(v)];
    let copies = [entype!(v + 1); 3];
    same_type(copies[0], copies[2]);
    let base = Pair {
        a: 0usize,
        b: 2usize,
    };
    let p = Pair {
        a: entype!(v),
        b: base.b,
    };
    a.value() + copies[1].value() + p.a.value() + p.b + base.a
}

#[test]
fn an_array_of_one_label_and_a_struct_of_every_field() {
    assert_eq!(one_label_in_an_array(3), 3 + 4 + 3 + 2);
}

/// A statement whose first label is its block's first names the block's
/// place after the variable that takes that label, for rustc's errors, also
/// when its value reads that name, as `first` does: the value runs after the
/// place is made, but the place's name has a hygiene of its own. So the value
/// reads the outer variable of that name, and runs in the order written.
#[entype]
fn named_places_read_the_outer_name(v: usize, log: &mut Vec<&'static str>) -> usize {
    let n = 5usize;
    let first = {
        let (x, n, y) = (n, entype!(logged(log, "n", v)), logged(log, "y", 2));
        x + n.value() + y
    };
    let second = {
        let Pair { b, a } = Pair {
            a: logged(log, "a", 1),
            b: entype!(logged(log, "b", v)),
        };
        a + b.value()
    };
    let third = {
        let p = (n, entype!(v), Some(n));
        p.0 + p.1.value() + p.2.unwrap_or(0)
    };
    first + second + third
}

#[test]
fn a_named_place_keeps_the_values_and_the_order() {
    let mut log = Vec::new();
    assert_eq!(
        named_places_read_the_outer_name(3, &mut log),
        (5 + 3 + 2) + (1 + 3) + (5 + 3 + 5)
    );
    assert_eq!(log, ["n", "y", "a", "b"]);
}

/// A place named after a label's `NAME @`, or `label` where no variable takes
/// the label, hides no variable or function of that name: code reads them
/// as it would without the attribute, in the body and in a block.
#[entype]
#[allow(non_snake_case)]
fn place_names_hide_nothing(v: usize) -> usize {
    fn A2() -> usize {
        1000
    }
    let A1 = 10usize;
    let label = 100usize;
    let n = entype!(A1 @ v + A1);
    let named = {
        let m = Some(entype!(A2 @ label));
        m.map_or(0, |m| m.value()) + A2()
    };
    let unnamed = {
        let k = Some(entype!(v));
        k.map_or(0, |k| k.value()) + label
    };
    // The value reads `t` in a string, as `format!` does: the place named
    // after `t` hides nothing from it either.
    let t = 5usize;
    let formatted = {
        let (s, t) = (format!("{t}"), entype!(v));
        s.len() + t.value()
    };
    n.value() + A1 + label + named + unnamed + formatted
}

#[test]
fn a_place_hides_no_name() {
    assert_eq!(
        place_names_hide_nothing(1),
        (1 + 10) + 10 + 100 + (100 + 1000) + (1 + 100) + (1 + 1)
    );
}

/// A `entype!` value that changes a variable an element before it reads: the
/// element reads the variable first, as written.
#[entype]
fn a_value_after_a_read(v: usize) -> (usize, usize) {
    fn pair<N: Nat>(x: usize, n: N) -> (usize, usize) {
        (x, n.value())
    }
    let mut x = v;
    pair(
        x,
        entype!({
            x += 10;
            x
        }),
    )
}

#[test]
fn a_value_runs_after_the_elements_before_it() {
    assert_eq!(a_value_after_a_read(3), (3, 13));
}

/// Pushes a label's value and gives the new length.
fn push<N: Nat>(v: &mut Vec<usize>, n: N) -> usize {
    v.push(n.value());
    v.len()
}

struct Holder<'a> {
    r: &'a mut Vec<usize>,
}

/// A `&mut` argument beside `entype!` is reborrowed, as without the attribute,
/// so it can be used again after the call: a field, and a name in a block
/// whose place is named after the statement's variable.
#[entype]
fn reborrows(h: &mut Holder, r: &mut Vec<usize>, v: usize) -> usize {
    push(h.r, entype!(v));
    h.r.push(0);
    let k = {
        let n = push(r, entype!(v + 1));
        n + 1
    };
    r.push(k);
    h.r.len() + r.len()
}

#[test]
fn a_mutable_reference_beside_a_label_is_reborrowed() {
    let (mut a, mut b) = (Vec::new(), Vec::new());
    let mut h = Holder { r: &mut a };
    assert_eq!(reborrows(&mut h, &mut b, 3), 2 + 2);
    assert_eq!((a, b), (vec![3, 0], vec![4, 2]));
}

/// A struct literal with a shorthand field, `a`, beside `entype!`: in a block
/// inside the function, and in the body of a function that returns
/// `impl Fn`.
#[entype]
fn shorthand_fields(v: usize) -> usize {
    let a = 7usize;
    {
        let p = Pair { a, b: entype!(v) };
        p.a + p.b.value()
    }
}

#[entype]
fn shorthand_fields_returning_impl(v: usize) -> impl Fn() -> usize {
    let a = 7usize;
    let p = Pair { b: entype!(v), a };
    let k = p.a + p.b.value();
    move || k
}

#[test]
fn a_shorthand_field_beside_a_label() {
    assert_eq!(shorthand_fields(3), 10);
    assert_eq!(shorthand_fields_returning_impl(3)(), 10);
}

/// A temporary beside `entype!` lives to the end of the statement, as without
/// the attribute: a `&str` of a `String` made in the call.
#[entype]
fn a_borrowed_temporary(v: usize) -> usize {
    fn show<N: Nat>(s: &str, n: N) -> usize {
        s.len() + n.value()
    }
    show(v.to_string().as_str(), entype!(v))
}

#[test]
fn a_temporary_beside_a_label_lives_to_the_end_of_the_statement() {
    assert_eq!(a_borrowed_temporary(3), 1 + 3);
    assert_eq!(a_borrowed_temporary(12), 2 + 12);
}

/// Logs its tag when it is dropped.
struct Noisy<'a>(&'a core::cell::RefCell<Vec<&'static str>>, &'static str);

impl Drop for Noisy<'_> {
    fn drop(&mut self) {
        self.0.borrow_mut().push(self.1);
    }
}

/// A temporary beside `entype!` is dropped at the end of its statement, before
/// the next one runs, and a lock guard taken in the statement is released
/// there too.
#[entype]
fn temporaries_dropped(
    log: &core::cell::RefCell<Vec<&'static str>>,
    m: &std::sync::Mutex<usize>,
    v: usize,
) -> (usize, bool) {
    fn look<N: Nat>(_: &Noisy, n: N) -> usize {
        n.value()
    }
    fn peek<N: Nat>(g: &std::sync::MutexGuard<'_, usize>, n: N) -> usize {
        **g + n.value()
    }
    let r = look(&Noisy(log, "temporary"), entype!(v));
    log.borrow_mut().push("next statement");
    let s = peek(&m.lock().unwrap(), entype!(v));
    let unlocked = m.try_lock().is_ok();
    (r + s, unlocked)
}

#[test]
fn a_temporary_beside_a_label_is_dropped_at_the_end_of_the_statement() {
    let log = core::cell::RefCell::new(Vec::new());
    let m = std::sync::Mutex::new(1);
    assert_eq!(temporaries_dropped(&log, &m, 2), (2 + 1 + 2, true));
    assert_eq!(log.into_inner(), ["temporary", "next statement"]);
}

/// A closure beside `entype!` gets the type the call expects, as without the
/// attribute: `|s| s.len()` its parameter's type, and `|x| x` the signature
/// `Fn(&u8) -> &u8`, which it has only when it is written as the argument.
#[entype]
fn closures_beside_a_label(v: usize) -> usize {
    fn apply<F: Fn(&str) -> usize, N: Nat>(f: F, n: N) -> usize {
        f("ab") + n.value()
    }
    fn apply_ref<F: Fn(&u8) -> &u8, N: Nat>(f: F, n: N) -> usize {
        usize::from(*f(&1)) + n.value()
    }
    let a = apply(|s| s.len(), entype!(v));
    let b = apply_ref(|x| x, entype!(v));
    a + b
}

#[test]
fn a_closure_beside_a_label_gets_the_expected_type() {
    assert_eq!(closures_beside_a_label(3), (2 + 3) + (1 + 3));
}

/// A nested function with a `where` clause that ends in a comma, as rustfmt
/// writes it: its body is the brace after the comma, so the block after the
/// function is the outer function's own.
#[entype]
fn nested_with_a_where_clause(v: usize) -> usize {
    fn twice<N>(n: N) -> usize
    where
        N: Nat,
    {
        2 * n.value()
    }
    {
        let n = entype!(v);
        twice(n)
    }
}

#[test]
fn a_nested_function_ends_at_its_body() {
    assert_eq!(nested_with_a_where_clause(3), 6);
}

/// Equations of type parameters, `#[entype(A = B + C)]`: the attribute writes
/// the where clause, `B: NatAdd<C, Output = A>`, and `A`, `B`, `C`: `Nat`.
#[entype(A = B + C)]
fn sum_of<A, B, C>(b: B, c: C) -> A {
    b.nat_add(c)
}

/// Several equations, `*` before `+`, parentheses, a literal and `-`: each
/// operation is a predicate of its own, on the types of its operands.
#[entype(A = B + 2 * C, D = (A + 1) * B, E = D - B)]
fn several<A, B, C, D, E>(b: B, c: C) -> (A, D, E) {
    let a: A = b.nat_add(U2::default().nat_mul(c));
    let d: D = a.nat_add(U1::default()).nat_mul(b);
    let e: E = d.nat_sub(b);
    (a, d, e)
}

/// An operation an equation names, `B + C` here, is that equation's type
/// parameter in the other bounds: `D = (B + C) * 2` is `A: NatMul<U2, Output =
/// D>`. Then `+` and `*` work on the parameters as on the numbers.
#[entype(A = B + C, D = (B + C) * 2)]
fn named_sum<A, B, C, D>(b: B, c: C) -> (A, D) {
    let a: A = b + c;
    (a, (b + c) * U2::default())
}

/// `max(..)` and `min(..)` of two expressions.
#[entype(A = max(B, C) + 1, M = min(B, C))]
fn ends<A, B, C, M>(b: B, c: C) -> (A, M) {
    (b.max(c).nat_add(U1::default()), b.min(c))
}

/// A literal past `U64`, beside `id` and `entype = PATH`.
#[entype(entype = crate::reexport::numbers, A = B + 100, id = 11)]
fn past_sixty_four<A, B>(b: B) -> A {
    b.nat_add(<entype::nat::Nat!(100)>::default())
}

#[test]
fn equations_of_static_numbers() {
    let a: U5 = sum_of(U2::default(), U3::default());
    assert_eq!(a.value(), 5);
    let (a, d, e) = several(U1::default(), U2::default());
    assert_eq!((a.value(), d.value(), e.value()), (5, 6, 5));
    let (a, m) = ends(U2::default(), U3::default());
    assert_eq!((a.value(), m.value()), (4, 2));
    let (a, d): (U5, entype::nat::Nat!(10)) = named_sum(U2::default(), U3::default());
    assert_eq!((a.value(), d.value()), (5, 10));
    let a: entype::nat::Nat!(103) = past_sixty_four(U3::default());
    assert_eq!(a.value(), 103);
}

/// A type parameter and an integer that a `macro_rules!` passes into an
/// equation, as `$b:ty` and `$c:literal`, are read as what they hold.
macro_rules! plus_constant {
    ($name:ident, $b:ty, $c:literal) => {
        #[entype(A = $b + $c)]
        fn $name<A, B>(b: B) -> A {
            b.nat_add(entype::algebra::U4::default())
        }
    };
}

plus_constant!(plus_four, B, 4);

#[test]
fn equations_take_terms_from_a_macro() {
    let a: entype::nat::Nat!(6) = plus_four(U2::default());
    assert_eq!(a.value(), 6);
}

/// The same functions, with labels from `entype!`: `n` and `m` are two labels,
/// and `n` and `n + 1` two numbers the types order, as `max` and `min` need.
#[entype]
fn equations_with_labels(v: usize, w: usize) -> (usize, usize, usize, usize) {
    let n = entype!(v);
    let m = entype!(w);
    let s = sum_of(n, m);
    same_type(s, n.nat_add(m));
    let (a, d, e) = several(n, m);
    let (top, low) = ends(n, n.nat_add(U1::default()));
    same_type(low, n);
    (
        s.value(),
        a.value() + d.value() + e.value(),
        top.value(),
        low.value(),
    )
}

#[test]
fn equations_of_labels() {
    // n = 2, m = 3: a = 2 + 6 = 8, d = (8 + 1) * 2 = 18, e = 18 - 2 = 16;
    // max(2, 3) + 1 = 4, min(2, 3) = 2.
    assert_eq!(equations_with_labels(2, 3), (5, 8 + 18 + 16, 4, 2));
}

/// Arrays whose lengths an equation relates.
#[cfg(feature = "alloc")]
#[entype(A = B + C)]
fn joined<A, B, C>(
    x: entype::array::Array<B, u32>,
    y: entype::array::Array<C, u32>,
) -> entype::array::Array<A, u32> {
    x.append(y)
}

#[cfg(feature = "alloc")]
#[entype]
fn joined_with_labels(v: usize, w: usize) -> usize {
    use entype::array::Array;
    let n = entype!(v);
    let m = entype!(w);
    let x: Array<_, u32> = range(Z, n).map(|i| i as u32).collect();
    let y: Array<_, u32> = range(Z, m).map(|i| 10 + i as u32).collect();
    let j = joined(x, y);
    // `j` has length `n + m`, so it zips with a range of `m + n`.
    let z: Array<_, _> = j.fixed_iter().zip_exact(range(Z, m.nat_add(n))).collect();
    z.len()
}

#[cfg(feature = "alloc")]
#[test]
fn equations_relate_array_lengths() {
    assert_eq!(joined_with_labels(2, 3), 5);
}

/// Commas inside a qualified path, a closure's return type, a cast's type or
/// a closure's parameters end no element of a value that holds `entype!`, even
/// where the closure or the `<` is not the first token of its element; and a
/// comparison's `<` and `>` still compare.
#[entype]
fn commas_that_end_no_element(v: usize) -> usize {
    use std::collections::HashMap;
    trait Tr<A, B> {
        fn f() -> usize;
    }
    impl Tr<u8, u16> for () {
        fn f() -> usize {
            1
        }
    }
    struct P<F, N> {
        f: F,
        n: N,
    }
    fn take<N: Nat>(a: usize, n: N) -> usize {
        a + n.value()
    }
    fn apply<F: Fn(u8) -> Result<u8, ()>, N: Nat>(f: F, n: N) -> usize {
        usize::from(f(2).unwrap()) + n.value()
    }
    fn call<N: Nat>(f: &dyn Fn(usize, usize) -> usize, n: N) -> usize {
        f(2, 3) + n.value()
    }
    fn take_pointer<T, N: Nat>(p: *const T, n: N) -> usize {
        usize::from(!p.is_null()) + n.value()
    }
    fn compare<N: Nat>(less: bool, n: N, more: bool) -> usize {
        usize::from(less) + n.value() + usize::from(more)
    }
    let m: HashMap<u8, u8> = HashMap::new();
    let a = take(<() as Tr<u8, u16>>::f(), entype!(v));
    let b = apply(|x: u8| -> Result<u8, ()> { Ok(x * 10) }, entype!(v));
    let c = take_pointer(&m as *const HashMap<u8, u8>, entype!(v));
    let d = call(&|x, y| x * y, entype!(v));
    let p = P {
        f: |x: usize, y: usize| x + y,
        n: entype!(v),
    };
    let (x, y) = (1, 2);
    let e = compare(x < y, entype!(v), y > x);
    a + b + c + d + (p.f)(1, 2) + p.n.value() + e
}

#[test]
fn commas_in_types_and_closures_split_nothing() {
    // 4 + 23 + 4 + 9 + 3 + 3 + 5
    assert_eq!(commas_that_end_no_element(3), 51);
}

/// `r#entype!` is `entype!`.
#[entype]
fn raw_name(v: usize) -> usize {
    let n = r#entype!(v);
    let (x, m) = (1usize, r#entype!(v + 1));
    n.nat_add(m).value() + x
}

#[test]
fn entype_may_be_a_raw_name() {
    assert_eq!(raw_name(2), 2 + 3 + 1);
}

/// A `macro_rules!` passes each fragment it fills in, but `ident`, `lifetime`
/// and `tt`, in a group without delimiters. `#[entype]` reads such a group as
/// what it holds: here a function's visibility, also an empty one, its ABI
/// and its body.
macro_rules! function_from_fragments {
    ($v:vis $name:ident, $abi:literal, $x:ident, $body:block) => {
        #[entype]
        $v extern $abi fn $name($x: usize) -> usize $body
    };
}

function_from_fragments!(pub public_fragments, "C", v, { let n = entype!(v); n.value() });
function_from_fragments!(pub(crate) crate_fragments, "C", v, { let n = entype!(v + 1); n.value() });
function_from_fragments!(private_fragments, "Rust", v, {
    let n = entype!(v + 2);
    n.value()
});

#[test]
fn a_function_from_fragments() {
    assert_eq!(public_fragments(1), 1);
    assert_eq!(crate_fragments(1), 2);
    assert_eq!(private_fragments(1), 3);
}

/// Types passed in as `$t:ty`, a bound as `$b:path` and a `$l:lifetime` in
/// the signature: in the parameters, the return type, the generic
/// parameters' bounds and the where clause.
macro_rules! signature_from_fragments {
    ($name:ident, $l:lifetime, $t:ty, $out:ty, $bound:path, $x:ident) => {
        #[entype]
        fn $name<$l, N: Nat + $bound>($x: &$l $t, w: N) -> $out
        where
            $t: $bound,
        {
            let n = entype!(*$x);
            (n.value() + w.value(), $x)
        }
    };
}

signature_from_fragments!(typed_fragments, 'a, usize, (usize, &'a usize), Copy, v);

#[test]
fn a_signature_from_fragments() {
    assert_eq!(typed_fragments(&3, U2::default()), (5, &3));
}

/// A pattern passed in as `$p:pat` takes a label, names as `$x:ident`, and
/// statements as `$t:tt` tokens.
macro_rules! patterns_from_fragments {
    ($name:ident, $x:ident, $p:pat, $q:pat, $n:ident, $m:ident; $($t:tt)*) => {
        #[entype]
        fn $name($x: usize) -> usize {
            let $p = entype!($x);
            let ($q, k) = (entype!($x + 1), 5);
            $($t)*
            $n.value() + $m.value() + k
        }
    };
}

patterns_from_fragments!(pattern_fragments, v, n, m, n, m; let j = entype!(v + 2); let _ = j.value(););

#[test]
fn patterns_and_tokens_from_fragments() {
    assert_eq!(pattern_fragments(1), 1 + 2 + 5);
}

/// `entype!` itself passed in as `$e:expr`: the value of a `let`, an argument
/// of a call, an element of a tuple, a field of a struct, after `&`, and a
/// statement of its own; and an iterator `entype!(iter $e)` counts.
macro_rules! calls_from_fragments {
    ($name:ident, $x:ident, $e:expr, $f:expr, $it:expr) => {
        #[entype]
        fn $name($x: &[usize]) -> usize {
            let a = $e;
            let b = core::convert::identity($e);
            let (c, d) = ($e, $f);
            let p = Pair { a: $e, b: $f };
            let r = &$f;
            $e;
            let it = entype!(iter $it);
            a.value() + b.value() + c.value() + d.value() + p.a.value() + p.b.value()
                + r.value() + it.count().value()
        }
    };
}

calls_from_fragments!(
    entype_fragments,
    xs,
    entype!(xs.len()),
    entype!(xs[0]),
    xs.iter()
);

#[test]
fn entype_calls_from_fragments() {
    // The length 3, the first element 7, and the iterator's count 3.
    assert_eq!(entype_fragments(&[7, 8, 9]), 3 + 3 + 3 + 7 + 3 + 7 + 7 + 3);
}

/// An expression passed in as `$e` stays one operand, as rustc reads it where
/// a `macro_rules!` writes it: `$e * 2` with `$e` = `a + b` is `(a + b) * 2`,
/// in a statement the attribute writes out again, beside `entype!`, in its
/// value, and before a method call. `$r.value()` with `$r` = `&entype!(a)`
/// calls `value` on the reference, so it gives a `usize`, not a `&usize`.
macro_rules! operands_from_fragments {
    ($name:ident, $a:ident, $b:ident, $e:expr, $r:expr) => {
        #[entype]
        fn $name($a: usize, $b: usize) -> [usize; 6] {
            let n = entype!($a);
            let (m, k) = (entype!($e * 2), $e * 2);
            let j = $e * 2;
            let s = $e.pow(2);
            let t: usize = $r.value();
            [n.value(), m.value(), k, j, s, t]
        }
    };
}

operands_from_fragments!(operand_fragments, a, b, a + b, &entype!(a));

#[test]
fn an_expression_from_a_fragment_is_one_operand() {
    // Read as `a + b * 2` and `a + b.pow(2)`, it would be [1, 5, 5, 5, 5, 1].
    assert_eq!(operand_fragments(1, 2), [1, 6, 6, 6, 9, 1]);
}

/// Statements passed in as `$s:stmt`, which come without their `;`, and an
/// `$i:item` right before a statement that binds a label.
macro_rules! statements_from_fragments {
    ($name:ident, $x:ident, $f:ident, $item:item, $last:expr; $($s:stmt;)*) => {
        #[entype]
        fn $name($x: usize) -> usize {
            $item
            let k = entype!($x);
            $($s;)*
            $f(k.value()) + $last
        }
    };
}

statements_from_fragments!(
    statement_fragments, v, ten, fn ten(x: usize) -> usize { x * 10 }, n.value() + m.value() + total;
    let n = entype!(v + 1);
    let (m, _) = (entype!(v + 2), 0);
    let mut total = 0;
    total += n.value();
);

#[test]
fn statements_and_items_from_fragments() {
    assert_eq!(statement_fragments(1), 10 + 2 + 3 + 2);
}

/// A block passed in as `$b:block` inside the body: the value of a `let`,
/// the branch of an `if`, and a statement of its own, which ends there.
macro_rules! blocks_from_fragments {
    ($name:ident, $x:ident, $b:block, $unit:block) => {
        #[entype]
        fn $name($x: usize) -> usize {
            let a = $b;
            let c = if $x > 0 $b else { 0 };
            $unit
            let n = entype!($x);
            a + c + n.value()
        }
    };
}

blocks_from_fragments!(
    block_fragments,
    v,
    {
        let k = entype!(v * 2);
        k.value()
    },
    {
        let u = entype!(v);
        let _ = u.value();
    }
);

#[test]
fn blocks_from_fragments() {
    assert_eq!(block_fragments(3), 6 + 6 + 3);
}

/// Attributes `#[$m]` with a `$m:meta`, on the function and on statements
/// that bind labels: `cfg(..)` leaves its label out and `expect(..)` is
/// expected once, as when written in place.
macro_rules! attributes_from_fragments {
    ($name:ident, $x:ident, $outer:meta, $off:meta, $expect:meta) => {
        #[$outer]
        #[entype]
        fn $name($x: usize) -> usize {
            let a = 5usize;
            #[$off]
            let a = entype!($x);
            #[$expect]
            let (unused, b) = (entype!($x), 1);
            a + b
        }
    };
}

attributes_from_fragments!(
    attribute_fragments,
    v,
    inline,
    cfg(any()),
    expect(unused_variables)
);

#[test]
fn attributes_from_fragments() {
    assert_eq!(attribute_fragments(3), 5 + 1);
}

/// A `$l:literal` as a label's value, an element and `id = $l`, a `$f:path`
/// called with a label, and `entype = $p` with a `$p:path`.
macro_rules! literals_and_paths_from_fragments {
    ($name:ident, $lit:literal, $f:path, $krate:path) => {
        #[entype(entype = $krate, id = $lit)]
        fn $name() -> usize {
            let n = entype!($lit);
            let (m, k) = ($f(entype!($lit)), $lit);
            n.value() + m.value() + k
        }
    };
}

literals_and_paths_from_fragments!(literal_fragments, 3, core::convert::identity, ::entype);

#[test]
fn literals_and_paths_from_fragments() {
    assert_eq!(literal_fragments(), 3 + 3 + 3);
}

/// An expression passed into an equation is one operand, as in parentheses:
/// `A = $e * 2` with `$e` = `B + C` is `A = (B + C) * 2`. A whole equation may
/// come as one `$e:expr` too.
macro_rules! equations_from_fragments {
    ($e:expr, $eq:expr) => {
        #[entype(A = $e)]
        fn fragment_sum<A, B, C>(b: B, c: C) -> A {
            b.nat_add(c)
        }

        #[entype(A = $e * 2)]
        fn fragment_twice<A, B, C>(b: B, c: C) -> A {
            b.nat_add(c).nat_mul(U2::default())
        }

        #[entype($eq)]
        fn fragment_equation<A, B, C>(b: B, c: C) -> A {
            b.nat_add(c)
        }
    };
}

equations_from_fragments!(B + C, A = B + C);

#[test]
fn equations_read_a_fragment_as_one_operand() {
    let a: U3 = fragment_sum(U1::default(), U2::default());
    let t: entype::nat::Nat!(6) = fragment_twice(U1::default(), U2::default());
    let e: U3 = fragment_equation(U1::default(), U2::default());
    assert_eq!((a.value(), t.value(), e.value()), (3, 6, 3));
}

/// The attribute passes items nested in the function on as they are, whatever
/// their attributes: a nested function's `#[entype]` may be imported under
/// another name, and a `const` or `static` may hold braces.
#[entype]
fn nested_items(v: usize) -> usize {
    use entype::entype as labels;
    #[labels]
    fn inner(v: usize) -> usize {
        let k = entype!(v);
        k.nat_mul(k).value()
    }
    struct Twice(usize);
    impl Twice {
        #[labels]
        fn get(&self) -> usize {
            let t = entype!(self.0);
            t.nat_add(t).value()
        }
    }
    mod nested {
        #[entype::entype]
        pub fn one() -> usize {
            let one = entype!({ 1 });
            entype::nat::Nat::value(one)
        }
    }
    const BRACED: usize = {
        let parts = [1, 2];
        parts[0] + parts[1]
    };
    static ALSO: usize = {
        let parts = [2, 2];
        parts[0] + parts[1]
    };
    let n = entype!(v);
    n.value() + inner(v) + Twice(v).get() + nested::one() + BRACED + ALSO
}

#[test]
fn nested_items_are_left_to_their_own_attributes() {
    assert_eq!(nested_items(3), 3 + 9 + 6 + 1 + 3 + 4);
}

/// `iter` starts the iterator form when a name, a literal, `&`, `::` or a block
/// follows it; after anything else it is the start of the value.
#[cfg(feature = "alloc")]
#[entype]
fn iter_or_value(xs: &[u8]) -> usize {
    fn iter(xs: &[u8]) -> usize {
        xs.len() * 10
    }
    let a = entype!(iter(xs)); // a call of the function `iter`
    let iter = [5usize, 6];
    let b = entype!(iter[1]); // an index into the variable `iter`
    // `iter ::core::..`, the iterator form, which rustfmt writes without the
    // space: the tokens are the same.
    let c = entype!(iter::core::iter::repeat_n(1u8, 3));
    let d = entype!(iter { (0..4).map(|i| i * 2) });
    let e = entype!(iter 0..5);
    a.value() + b.value() + c.count().value() + d.count().value() + e.count().value()
}

#[cfg(feature = "alloc")]
#[test]
fn iter_is_the_iterator_form_only_before_the_start_of_an_expression() {
    assert_eq!(iter_or_value(&[1, 2]), 20 + 6 + 3 + 4 + 5);
}

/// `#[cfg(..)]` on statements and on fields that bind labels: what it leaves
/// out takes its labels with it, a variable it would have shadowed stays, and
/// each later label keeps its slot, so the attribute's arguments can name it.
#[entype(N + K)]
fn cfg_labels<N>(m: N, v: usize) -> usize {
    let a = 5usize;
    #[cfg(any())]
    let a = entype!(v);
    #[cfg(any())]
    let (x, y) = (entype!(v), entype!(v));
    #[cfg(feature = "macros")]
    let b = entype!(v + 1);
    let p = Pair {
        #[cfg(any())]
        a: entype!(v),
        #[cfg(feature = "macros")]
        a: 7usize,
        b: entype!(v),
    };
    let inner = {
        let w = 1usize;
        #[cfg(any())]
        let w = entype!(v);
        #[cfg(any())]
        let (z, _) = (entype!(v), 0);
        let z = entype!(v);
        w + z.value()
    };
    let k = entype!(K @ v);
    a + b.value() + p.a + p.b.value() + inner + m.nat_add(k).value()
}

#[entype]
#[test]
fn cfg_leaves_labels_out_and_keeps_the_slots() {
    let m = entype!({ 1 });
    assert_eq!(cfg_labels(m, 2), 5 + 3 + 7 + 2 + (1 + 2) + (1 + 2));
}

/// A `const fn` that binds no label stays `const`, so its equations work in a
/// constant.
#[entype(A = B + C)]
const fn const_sum<A, B, C>(v: usize, _: PhantomData<(A, B, C)>) -> usize {
    v + 1
}

const CONST_SUM: usize = const_sum::<U3, U1, U2>(1, PhantomData);

#[test]
fn a_const_fn_without_labels_stays_const() {
    assert_eq!(CONST_SUM, 2);
}
