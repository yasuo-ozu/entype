//! Labeled runtime numbers, exercised through the public API only.
//!
//! Everything here is about the one thing a label buys: differently named
//! runtime numbers are different types, so code cannot mix them by accident,
//! and arithmetic over them normalises so that expressions denoting the same
//! number *are* the same type. The negative half — that mixing them fails to
//! compile — lives in `tests/ui/alloc/fail_label_mismatch.rs`, since a compile
//! error cannot be asserted from here.
//!
//! Numbers with the same label agree because safe code cannot break that:
//! `entype!` gives each number it labels a new label, and `same_as` checks.
//! With `serde`, a labeled number does not deserialize.
//!
//! Labels come from `entype!`, and code never names their types: checks of a
//! type compare it with another number's (`same_type`). `Nat!` over label types
//! is tested in the crate's own tests (`src/nat.rs`).
#![cfg(feature = "macros")]

// Labels and the whole normal form work without an allocator; only the
// container tests below need one.

use entype::algebra::*;
#[cfg(feature = "alloc")]
use entype::array::*;
use entype::entype;
#[cfg(feature = "alloc")]
use entype::iter::{FixedIterator, IntoFixedIterator, range};
use entype::nat::*;
use entype::poly::Poly;

/// Compiles only when both arguments have the same type.
fn same_type<T>(_: T, _: T) {}

// ---------------------------------------------------------------------------
// What a label keeps apart
// ---------------------------------------------------------------------------

#[cfg(feature = "alloc")]
#[test]
#[entype]
fn same_label_containers_zip_without_a_length_question() {
    let rows = entype!({ 4 });

    // Both vectors are built at the *same* value, and say so in the type.
    let names: Array<_, i32> = range(Z, rows).map(|i| i as i32).collect();
    let flags: Array<_, u8> = range(Z, rows).map(|i| (i % 2) as u8).collect();

    // `zip_exact` takes a fixed iterator of the same count `D`, so this only
    // type-checks because the names agree. Two differently named numbers are a
    // compile error, which is the mistake a label exists to catch.
    let zipped: Array<_, _> = names
        .into_fixed_iter()
        .zip_exact(flags.into_fixed_iter())
        .collect();
    assert_eq!(
        zipped.iter().cloned().collect::<Vec<_>>(),
        vec![(0, 0), (1, 1), (2, 0), (3, 1)]
    );
}

#[test]
#[entype]
fn a_label_is_carried_through_the_type_not_the_value() {
    let rows = entype!({ 5 });
    // A label is a phantom: it changes the type and nothing about the value or
    // its number, so a labeled number costs exactly what a `usize` costs.
    assert_eq!(core::mem::size_of_val(&rows), core::mem::size_of::<usize>());
    // And `Debug` shows the value, not the label.
    assert_eq!(format!("{rows:?}"), "Poly(5)");
}

#[test]
#[entype]
fn entype_gives_each_number_its_own_label() {
    let a = entype!({ 3 });
    let b = entype!({ 3 });
    // Equal values, but two labels: two types, so the sum keeps both terms
    // and the comparison is left to run time.
    let _: Poly<_, _> = a.nat_add(b);
    // Every labeled number is a `Poly`, and `Debug` prints its value.
    assert_eq!(format!("{:?}", a.nat_add(b)), "Poly(6)");
    assert_eq!(a.nat_add(b).value(), 6);
    let ord: core::cmp::Ordering = a.cmp(b);
    assert_eq!(ord, core::cmp::Ordering::Equal);
}

// ---------------------------------------------------------------------------
// Getting a number under a name
// ---------------------------------------------------------------------------

/// A length arriving from outside is a `usize`, named by nobody. `entype!`
/// gives it a label of its own, and `same_as` moves it under an existing one
/// after comparing the values.
#[test]
#[entype]
fn same_as_is_the_checked_way_into_a_label() {
    let rows = entype!({ 5 });
    {
        let five = entype!({ 5 });
        let four = entype!({ 4 });

        // Of the right length: adopt the name.
        let adopted = five.same_as(rows).expect("5 == 5");
        same_type(adopted, rows);
        assert_eq!(adopted.value(), 5);

        // Of the wrong length: rejected here rather than surfacing later.
        assert!(four.same_as(rows).is_none());
    };
}

#[cfg(feature = "alloc")]
#[test]
#[entype]
fn a_vector_reports_the_label_it_was_built_at() {
    let cols = entype!({ 3 });
    let v: Array<_, i32> = range(Z, cols).map(|i| i as i32).collect();
    assert_eq!(v.dim(), cols);
    same_type(v.dim(), cols);
    assert_eq!(v.dim().value(), 3);
}
// ---------------------------------------------------------------------------
// What arithmetic does with a label
// ---------------------------------------------------------------------------

#[test]
#[entype]
fn a_sum_of_two_named_numbers_is_a_polynomial() {
    let rows = entype!({ 3 });
    let cols = entype!({ 4 });
    let sum = rows.nat_add(cols);
    assert_eq!(sum.value(), 7);
    // Not a single label any more: two labels survive, so it takes the normal
    // form that keeps both.
    let _: Poly<_, _> = sum;
    assert_eq!(format!("{sum:?}"), "Poly(7)");
}

#[test]
#[entype]
fn commuted_operands_give_the_identical_type() {
    // This is the whole point of normalising. Under a syntactic label these
    // were different types bridged by a proof; here there is nothing to prove.
    let rows = entype!({ 3 });
    let cols = entype!({ 4 });
    same_type(rows.nat_add(cols), cols.nat_add(rows));
}

#[test]
#[entype]
fn associativity_and_constant_folding_are_definitional() {
    let rows = entype!({ 3 });
    let cols = entype!({ 4 });
    // `(rows + 3) + cols` and `3 + (cols + rows)` denote one number, so they
    // are one type — no lemma, no recast, no runtime comparison.
    let lhs = rows.nat_add(U3::default()).nat_add(cols);
    let rhs = U3::default().nat_add(cols.nat_add(rows));
    same_type(lhs, rhs);
    assert_eq!(lhs.value(), 10);
    assert_eq!(rhs.value(), 10);
}

#[test]
#[entype]
fn a_static_operand_folds_into_the_constant() {
    let rows = entype!({ 3 });
    // Adding zero gets the original number back, rather than a one-term
    // polynomial that no longer unifies with it.
    same_type(rows.nat_add(U0::default()), rows);
    same_type(U1::default().nat_mul(rows), rows);
    let _: U0 = U0::default().nat_mul(rows);
}

#[test]
#[entype]
fn repeated_addition_and_scaling_agree() {
    let rows = entype!({ 3 });
    same_type(rows.nat_add(rows), U2::default().nat_mul(rows));
    assert_eq!(rows.nat_add(rows).value(), 6);
}

#[test]
#[entype]
fn a_product_of_two_named_numbers_keeps_both() {
    let rows = entype!({ 3 });
    let cols = entype!({ 4 });
    let area = rows.nat_mul(cols);
    assert_eq!(area.value(), 12);
    // Commutes definitionally, as a sum does.
    same_type(area, cols.nat_mul(rows));
    // And a square has a place of its own, so `n * n` is not `n`.
    let square = rows.nat_mul(rows);
    assert_eq!(square.value(), 9);
}

#[test]
#[entype]
fn a_polynomial_composes_with_further_arithmetic() {
    let rows = entype!({ 3 });
    let cols = entype!({ 4 });
    // 4*rows^2 + 2*rows, the shape a packed tableau's length takes.
    let twice = U2::default().nat_mul(rows);
    let tableau = twice.nat_mul(twice).nat_add(twice);
    assert_eq!(tableau.value(), 42);
    // Distributes: `cols * (rows + cols)` is `cols*rows + cols*cols`.
    same_type(
        cols.nat_mul(rows.nat_add(cols)),
        cols.nat_mul(rows).nat_add(cols.nat_mul(cols)),
    );
}

#[cfg(feature = "alloc")]
#[test]
#[entype]
fn derived_numbers_keep_containers_together() {
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    let a: Array<_, i32> = range(Z, rows.nat_add(cols)).map(|i| i as i32).collect();
    let b: Array<_, i32> = range(Z, cols.nat_add(rows))
        .map(|i| (i as i32) * 10)
        .collect();
    // Zipping needs the two lengths to be one type, and they are.
    let zipped: Array<_, _> = a.into_fixed_iter().zip_exact(b.into_fixed_iter()).collect();
    assert_eq!(zipped.len(), 5);
}

// ---------------------------------------------------------------------------
// Zero, and exact differences
// ---------------------------------------------------------------------------

#[test]
#[entype]
fn zero_absorbs_a_named_number() {
    // `n * 0 == 0` for every `n`, so `x * 0` and `0` are one type.
    let rows = entype!({ 5 });
    let _: U0 = rows.nat_mul(U0::default());
    let _: U0 = U0::default().nat_mul(rows);
}

#[test]
#[entype]
fn a_difference_removes_terms_exactly() {
    let rows = entype!({ 3 });
    let cols = entype!({ 4 });
    // The right side is at most the left in every term, so the difference is
    // the remaining terms, in normal form.
    same_type(rows.nat_add(cols).nat_sub(rows), cols);
    let _: U3 = rows.nat_add(U3::default()).nat_sub(rows);
    same_type(U2::default().nat_mul(rows).nat_sub(rows), rows);
    same_type(
        rows.nat_add(cols)
            .nat_add(U2::default())
            .nat_sub(U1::default()),
        cols.nat_add(rows).nat_add(U1::default()),
    );
    assert_eq!(rows.nat_add(cols).nat_sub(rows).value(), 4);
    assert_eq!(U2::default().nat_mul(rows).nat_sub(rows).value(), 3);
    // `rows - cols` and `rows - 1` do not compile; pinned in `tests/ui`.
}

// ---------------------------------------------------------------------------
// Comparison
// ---------------------------------------------------------------------------

#[test]
#[entype]
fn a_named_number_equals_itself_by_type() {
    let rows = entype!({ 3 });
    same_type(rows.cmp(rows), Equal);
}

#[test]
#[entype]
fn an_extra_term_proves_only_a_half() {
    let rows = entype!({ 3 });
    let cols = entype!({ 4 });
    // `rows <= rows + cols`, because `cols` may be zero.
    let ord: AtMost = rows.cmp(rows.nat_add(cols));
    assert_eq!(ord.get(), core::cmp::Ordering::Less);
    // A constant excess is strict, though.
    same_type(rows.cmp(rows.nat_add(cols).nat_add(U1::default())), Less);
}

// ---------------------------------------------------------------------------
// The ordering markers as bounds, over polynomials as well as statics
// ---------------------------------------------------------------------------

fn assert_lt<A: NatCmp<B>, B: Nat>(_: A, _: B)
where
    <A as NatCmp<B>>::Out: IsLess,
{
}
fn assert_le<A: NatCmp<B>, B: Nat>(_: A, _: B)
where
    <A as NatCmp<B>>::Out: IsAtMost,
{
}
fn assert_ge<A: NatCmp<B>, B: Nat>(_: A, _: B)
where
    <A as NatCmp<B>>::Out: IsAtLeast,
{
}
fn assert_eq_numbers<A: NatCmp<B>, B: Nat>(_: A, _: B)
where
    <A as NatCmp<B>>::Out: IsEqual,
{
}

#[test]
#[entype]
fn the_orderings_decide_between_derived_numbers() {
    let r = entype!({ 3 });
    let c = entype!({ 4 });
    let (one, three) = (U1::default(), U3::default());

    // Strict, because the excess is a constant.
    assert_lt(r, r.nat_add(c).nat_add(one));
    // Only a half, because `c` may be zero.
    assert_le(r, r.nat_add(c));
    assert_ge(r.nat_add(c), r);
    // Equal, and the two spellings are one type, so there is nothing to prove.
    assert_eq_numbers(r.nat_add(three).nat_add(c), three.nat_add(c.nat_add(r)));
    // Still works between two statics, as before.
    assert_lt(three, U5::default());
}

#[test]
#[entype]
fn min_and_max_pick_a_side_when_the_comparison_decides() {
    let rows = entype!({ 3 });
    let cols = entype!({ 4 });

    // `rows <= rows + cols` whatever `cols` is, so the smaller *is* `rows` —
    // by type, not by a runtime branch.
    let smaller = rows.min(rows.nat_add(cols));
    same_type(smaller, rows);
    assert_eq!(smaller.value(), 3);
    let larger = rows.max(rows.nat_add(cols));
    same_type(larger, rows.nat_add(cols));
    assert_eq!(larger.value(), 7);

    // A constant excess decides it strictly, in either argument order.
    let m = rows.nat_add(U1::default()).min(rows);
    same_type(m, rows);
    assert_eq!(m.value(), 3);

    // Two numbers neither of which dominates have no min or max: that does not
    // compile, and is pinned in `tests/ui`.
    let _: core::cmp::Ordering = rows.cmp(cols);
}

#[test]
#[entype]
fn zero_is_at_most_every_number() {
    // `0 <= x` holds for every `x`, so min and max against zero are decided.
    let rows = entype!({ 4 });
    let _: U0 = U0::default().min(rows);
    let _: U0 = rows.min(U0::default());
    same_type(U0::default().max(rows), rows);
    same_type(rows.max(U0::default()), rows);

    // The orderings themselves, not just what they pick.
    let _: AtMost = U0::default().cmp(rows);
    let _: AtLeast = rows.cmp(U0::default());
}

// ---------------------------------------------------------------------------
// Contexts
// ---------------------------------------------------------------------------
//
// That two contexts with one key do not combine is pinned in `tests/ui`, as
// `fail_label_context_*`. Here, the second context is a block inside the
// function's body, which has the larger key.

#[test]
#[entype]
fn static_numbers_combine_with_any_context() {
    let rows = entype!({ 2 });
    {
        let width = entype!({ 5 });
        // A static number keeps the label and its context.
        same_type(rows.nat_add(U3::default()).nat_sub(U3::default()), rows);
        same_type(width.nat_mul(U2::default()), width.nat_add(width));
        assert_eq!(rows.nat_add(U3::default()).value(), 5);
        assert_eq!(width.nat_mul(U2::default()).value(), 10);
    }
}

#[test]
#[entype]
fn the_same_index_in_two_contexts_names_two_numbers() {
    // `rows` and `width` are the first label of their contexts, and hold
    // different values, which is allowed: each context numbers its own labels.
    let rows = entype!({ 2 });
    let five = entype!({ 5 });
    {
        let width = entype!({ 5 });
        let height = entype!({ 7 });
        assert_eq!(rows.nat_mul(rows).value(), 4);
        assert_eq!(width.nat_mul(height).value(), 35);
        // A checked relabel still moves a number between contexts.
        assert!(rows.same_as(width).is_none());
        assert!(five.same_as(width).is_some());
    }
}

#[test]
#[entype]
fn two_contexts_with_ordered_keys_combine() {
    let rows = entype!({ 2 });
    {
        let width = entype!({ 5 });
        // The block's context has the larger key: the sum is a number of it,
        // with the constant `rows`, whichever side it is written on.
        let sum = rows.nat_add(width);
        same_type(sum, width.nat_add(rows));
        assert_eq!(sum.value(), 7);
        // With no label of the block's context left, it is `rows` again, and
        // with no `rows`, `width`.
        same_type(sum.nat_sub(width), rows);
        same_type(sum.nat_sub(rows), width);
        // `rows * width` has the coefficient `rows`.
        assert_eq!(rows.nat_mul(width).value(), 10);
    }
}

/// Generic over the numbers, as any generic code: two of the caller's numbers
/// meet under an ordinary bound.
fn area<R: NatMul<C>, C: Nat>(rows: R, cols: C) -> Nat!(R * C) {
    rows.nat_mul(cols)
}

#[test]
#[entype]
fn a_generic_function_takes_labels_as_numbers() {
    let rows = entype!({ 2 });
    let cols = entype!({ 3 });
    assert_eq!(area(rows, cols).value(), 6);
    same_type(area(rows, cols), rows.nat_mul(cols));
    // Different labels, one context: compared at run time.
    let _: core::cmp::Ordering = rows.cmp(cols);
}

#[cfg(feature = "alloc")]
#[test]
#[entype]
fn containers_work_in_generic_code() {
    use entype::matrix::Matrix;

    fn product<R, I>(rows: R, inner: I) -> usize
    where
        R: NatMul<I> + NatMul<R>,
        I: NatMul<R>,
    {
        let left = Matrix::from_fn_with(rows, inner, |r, c| r + c);
        let right = Matrix::from_fn_with(inner, rows, |r, c| r * c);
        // The shared dimension is one number, so this cannot fail.
        let p = left.dot(&right);
        let a: Array<_, _> = range(Z, rows).map(|i| i).collect();
        let b: Array<_, _> = range(Z, rows).map(|i| i * 2).collect();
        let z: Array<_, _> = a.into_fixed_iter().zip_exact(b.into_fixed_iter()).collect();
        p.rows().value() + z.len()
    }

    let total = {
        let rows = entype!({ 2 });
        let inner = entype!({ 3 });
        product(rows, inner)
    };
    assert_eq!(total, 2 + 2);
}

// ---------------------------------------------------------------------------
// Overflow
// ---------------------------------------------------------------------------
//
// A wrapped value would break a label: with `a = usize::MAX`, `a + b` would
// wrap to a small number, and `a.min(a + b)`, which the types decide is `a`,
// would put that number under `a`'s label. So arithmetic panics instead, in
// release builds too.

#[test]
#[should_panic(expected = "the sum overflows usize")]
#[entype]
fn a_sum_that_overflows_panics() {
    let a = entype!(usize::MAX);
    let b = entype!({ 1 });
    let _ = a.min(a.nat_add(b));
}

#[test]
#[should_panic(expected = "the product overflows usize")]
#[entype]
fn a_product_that_overflows_panics() {
    let a = entype!(usize::MAX);
    let _ = a.nat_mul(U2::default());
}

// ---------------------------------------------------------------------------
// What `entype!` takes
// ---------------------------------------------------------------------------

fn is_label<N: Label>(_: N) {}
fn is_static<N: Static>(_: N) {}

#[test]
#[entype]
fn an_integer_literal_is_a_static_number() {
    same_type(entype!(3), U3::default());
    same_type(entype!(3usize), U3::default());
    same_type(entype!(0x10), U16::default());
    is_static(entype!(64));
    // It is no label, so it may stand where a label may not: in another
    // macro's arguments, or in an expression.
    assert_eq!(entype!(4).value(), 4);
    let n = entype!({ 2 });
    same_type(n + entype!(1), n + U1::default());
    // With a name, it is a label of that value.
    let k = entype!(K @ 3);
    is_label(k);
    assert_eq!(k.value(), 3);
}

#[test]
#[entype]
fn any_expression_makes_a_label() {
    let words = ["a", "bb", "ccc"];
    let n = entype!(words.len() * 2);
    is_label(n);
    assert_eq!(n.value(), 6);
    let (a, b) = (entype!(n.value() + 1), entype!(words[1].len()));
    assert_eq!((a.value(), b.value()), (7, 2));
    let m = entype!(M @ if n.value() > 3 { 10 } else { 20 });
    assert_eq!(m.value(), 10);
}

#[cfg(feature = "alloc")]
#[test]
#[entype]
fn an_iterator_of_exact_size_needs_no_iter() {
    let v = vec![10, 20, 30];
    // By reference, by value, and a range: each count is a new label.
    let refs = entype!(&v);
    let n = refs.count();
    is_label(n);
    let doubled: Array<_, i32> = refs.map(|x| x * 2).collect();
    assert_eq!(*doubled, [20, 40, 60]);
    let owned = entype!(v);
    assert_eq!(owned.count().value(), 3);
    let total: usize = entype!(0..4).into_iter().sum();
    assert_eq!(total, 6);
}

#[test]
#[entype]
fn the_type_of_the_value_picks_the_form() {
    // One shape of call, two forms: a `usize` makes a label of its value, an
    // iterator a label of its length.
    let len = 3;
    let n = entype!(len);
    let it = entype!([1u8, 2, 3]);
    let len_of_it = entype::iter::FixedIterator::count(&it);
    assert_eq!((n.value(), len_of_it.value()), (3, 3));
    // An integer the types have not fixed yet is taken as a `usize`.
    let m = entype!(len + 2);
    assert_eq!(m.value(), 5);
}
