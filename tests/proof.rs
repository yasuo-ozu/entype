//! `below`, `at_most`, `above` and `at_least` give a proof only when the
//! check holds, and
//! `transit` chains two proofs through the number they share. `InRange` holds
//! its five numbers. `Within` takes a proof or a number whose type lies in a
//! range.
//!
//! The compile-fail half, that a proof stays in the block of its labels and
//! chains only through the number the two proofs share, is in `tests/ui`.
#![cfg(feature = "macros")]

use entype::algebra::*;
use entype::entype;
use entype::nat::Nat;
use entype::proof::UsizeBounds;
use entype::proof::{InRange, Within};
use entype::scope::if_equal;

/// Compiles only for a proof that `N < UB`.
fn below<LB, N, UB, DL, DU>(_: InRange<LB, N, UB, DL, DU>, _: N, _: UB) {}

/// Compiles only if `evidence` shows that `lb <= n < ub`.
fn shows_in_range<LB, UB, P: Within<LB, UB>>(_evidence: P, _n: P::N, _lb: LB, _ub: UB) {}

fn same_type<T>(_: T, _: T) {}

#[test]
#[entype]
fn each_check_runs_its_callback_only_when_it_holds() {
    let a = entype!({ 2 });
    let b = entype!({ 3 });
    let c = entype!({ 3 });
    assert!(a.below(b).is_some());
    assert!(b.below(c).is_none());
    assert!(c.below(a).is_none());
    assert!(a.at_most(b).is_some());
    assert!(b.at_most(c).is_some());
    assert!(b.at_most(a).is_none());

    // Static numbers and sums of labels, on either side.
    assert!(U2::default().below(b).is_some());
    assert!(a.nat_add(b).at_most(U5::default()).is_some());
    assert!(a.nat_add(b).below(U5::default()).is_none());

    // A failed check gives no proof.
    assert!(b.below(a).is_none());
}

#[test]
#[entype]
fn an_in_range_holds_its_five_numbers() {
    let a = entype!({ 1 });
    let b = entype!({ 4 });
    let p = a.below(b).unwrap();
    let q = p;
    below(p, a, b);
    below(q, a, b);
    // `0 <= a < b`, at distances `a` and `b - a`; it derefs to `a`.
    assert_eq!(
        (p.lb(), *p, p.ub(), p.dl(), p.du()),
        (U0::default(), a, b, 1, 3)
    );
    assert_eq!(p.value(), 1);
    // Two labels and two distances, each a `usize`; the bound `U0` takes
    // no space.
    assert_eq!(
        core::mem::size_of_val(&p),
        4 * core::mem::size_of::<usize>()
    );
    assert!(format!("{p:?}").starts_with("InRange {"));

    // `a <= b` is `0 <= a < b + 1`.
    let r = a.at_most(b).unwrap();
    below(r, a, b.nat_add(U1::default()));
    assert_eq!((r.dl(), r.du()), (1, 4));
}

#[test]
#[entype]
fn new_checks_and_new_unchecked_trusts() {
    // `InRange::new` takes static bounds and checks the number.
    let p = InRange::<U1, _, U5>::new(U2::default()).unwrap();
    assert_eq!((p.dl(), p.du()), (1, 3));
    assert!(InRange::<U1, _, U5>::new(U5::default()).is_none());
    assert!(InRange::<U1, _, U5>::new(U0::default()).is_none());
    assert!(InRange::<U0, _, U5>::new(U0::default()).is_some());

    {
        let a = entype!({ 2 });
        let n = entype!({ 5 });
        assert!(InRange::<U0, _, U3>::new(a).is_some());
        assert!(InRange::<U0, _, U3>::new(n).is_none());
    };
    // SAFETY: 0 <= 1 < 5.
    let p = unsafe { InRange::<U0, _, U5>::new_unchecked(U1::default()) };
    assert_eq!(p.value(), 1);
    #[cfg(feature = "alloc")]
    {
        use entype::array::Array;
        use entype::iter::{FixedIterator, range};
        let v: Array<U5, usize> = range(Z, U5::default()).map(|i| i * 10).collect();
        assert_eq!(v[p], 10);
    }
}

#[test]
#[entype]
fn new_in_range_takes_the_bounds_as_values() {
    // Labels as the bounds: `a <= i < n`, checked at run time.
    let a = entype!({ 1 });
    let i = entype!({ 3 });
    let n = entype!({ 5 });
    let p = InRange::new_in_range(a, i, n).unwrap();
    assert_eq!((p.lb(), *p, p.ub(), p.dl(), p.du()), (a, i, n, 2, 2));
    assert!(InRange::new_in_range(i, a, n).is_none()); // a is below the lower bound
    assert!(InRange::new_in_range(a, n, n).is_none()); // n is not below n
    // A plain `usize`, as an index from outside, between two numbers.
    let q = InRange::new_in_range(U0::default(), 4usize, n).unwrap();
    assert_eq!((*q, q.dl(), q.du()), (4, 4, 1));
    assert!(InRange::new_in_range(U0::default(), 5usize, n).is_none());
    // SAFETY: 0 <= 1 < 5.
    let r = unsafe { InRange::new_in_range_unchecked(U0::default(), U1::default(), n) };
    assert_eq!((r.dl(), r.du()), (1, 4));
    #[cfg(feature = "alloc")]
    {
        use entype::array::Array;
        use entype::iter::{FixedIterator, range};
        let v: Array<_, usize> = range(Z, n).map(|x| x * 10).collect();
        assert_eq!(v[r], 10);
    }
}

#[test]
#[entype]
fn by_types_gives_typed_distances_with_no_check() {
    // Static numbers: the distances are numbers too, so nothing takes space.
    let p = InRange::by_types(U1::default(), U2::default(), U5::default());
    let (_, _): (U1, U3) = (p.dl(), p.du());
    assert_eq!(core::mem::size_of_val(&p), 0);

    {
        let m = entype!({ 2 });
        let n = entype!({ 3 });
        // `0 <= m < m + n + 1`: the distance up is the number `n + 1`.
        let len = m.nat_add(n).nat_add(U1::default());
        let p = InRange::by_types(Z, m, len);
        same_type(p.du(), n.nat_add(U1::default()));
        same_type(p.dl(), m);
        assert_eq!(p.du().value(), 4);
    };
}

#[test]
#[entype]
fn transit_chains_through_the_shared_number() {
    let a = entype!({ 1 });
    let b = entype!({ 2 });
    let c = entype!({ 4 });
    let d = entype!({ 5 });
    let ab = a.below(b).unwrap();
    let bc = b.below(c).unwrap();
    let cd = c.below(d).unwrap();

    below(ab.transit(bc), a, c);
    below(ab.transit(bc).transit(cd), a, d);
    below(ab.transit(bc.transit(cd)), a, d);
    // The lower bound stays, and the distance up is worked out again.
    let ad = ab.transit(bc).transit(cd);
    assert_eq!((ad.lb(), ad.dl(), ad.du()), (U0::default(), 1, 4));
    // After `b <= c`, the bound is `c + 1`.
    let bc1 = b.at_most(c).unwrap();
    below(ab.transit(bc1), a, c.nat_add(U1::default()));
}

#[test]
#[entype]
fn a_proof_between_static_numbers_needs_no_annotation() {
    let p = U2::default().below(U3::default()).unwrap();
    below(p, U2::default(), U3::default());
    assert!(U4::default().at_most(U3::default()).is_none());
    assert!(1usize.at_most(U2::default()).is_some());
    {
        let n = entype!({ 9 });
        let big = U3::default().below(n).unwrap();
        below(p.transit(big), U2::default(), n);
    };
}

#[test]
#[entype]
fn evidence_is_a_proof_or_a_number_the_types_place() {
    let a = entype!({ 1 });
    let n = entype!({ 4 });
    let z = U0::default();

    // Proofs checked at run time, for their own bounds and wider ones.
    shows_in_range(a.below(n).unwrap(), a, z, n);
    shows_in_range(a.below(n).unwrap(), a, z, n.inc());
    shows_in_range(a.at_most(n).unwrap(), a, z, n.inc());
    let p = InRange::<U1, _, U5>::new(U2::default()).unwrap();
    shows_in_range(p, U2::default(), U1::default(), U5::default());
    shows_in_range(p, U2::default(), z, U6::default());

    // Numbers whose types are in the range, with no check.
    shows_in_range(U3::default(), U3::default(), z, U5::default());
    shows_in_range(U3::default(), U3::default(), U3::default(), U4::default());
    shows_in_range(a, a, z, a.inc());
    shows_in_range(a, a, z, a.nat_add(n).inc());
    shows_in_range(a.nat_add(n), a.nat_add(n), a, a.nat_add(n).inc());
}

#[test]
#[entype]
fn every_number_is_below_inf() {
    /// Compiles only if the types put `n` below `Inf`.
    fn below_inf<N: NatCmp<Inf, Out = Less>>(_: N) {}

    below_inf(U0::default());
    below_inf(U64::default());
    let _: Compare<U9, Inf> = Less;
    {
        let a = entype!({ 3 });
        let n = entype!({ 5 });
        below_inf(a);
        below_inf(a.nat_add(n).nat_mul(n));

        // `Within<LB, Inf>`: at least `LB`, with no upper bound.
        shows_in_range(U3::default(), U3::default(), U2::default(), Inf);
        shows_in_range(
            a.nat_add(U2::default()),
            a.nat_add(U2::default()),
            U2::default(),
            Inf,
        );
        shows_in_range(a, a, U0::default(), Inf);
        // A proof with any upper bound shows it too.
        shows_in_range(a.below(n).unwrap(), a, U0::default(), Inf);
        let p = InRange::<U1, _, U5>::new(U2::default()).unwrap();
        shows_in_range(p, U2::default(), U1::default(), Inf);
    };
}

#[test]
#[entype]
fn if_ge_and_if_gt_give_a_lower_bound() {
    let i = entype!({ 3 });
    let m = entype!({ 3 });
    let n = entype!({ 5 });
    // `i >= m`, with no upper bound.
    let p = i.at_least(m).unwrap();
    assert_eq!((p.lb(), *p, p.ub(), p.dl(), p.du()), (m, i, Inf, 0, Inf));
    shows_in_range(p, i, m, Inf);
    // `i > 2` is `i >= 3`.
    let q = i.above(U2::default()).unwrap();
    same_type(q.lb(), U3::default());
    assert_eq!(q.dl(), 0);
    assert!(i.above(m).is_none());
    assert!(i.at_least(n).is_none());
    assert!(3usize.at_least(U3::default()).is_some());
}

#[test]
#[entype]
fn a_check_on_a_proof_keeps_its_other_bound() {
    let i = entype!({ 3 });
    let n = entype!({ 5 });
    // `2 <= i`, then `i < n`: `2 <= i < n`.
    let low = i.at_least(U2::default()).unwrap();
    let both = low.below(n).unwrap();
    assert_eq!(
        (both.lb(), *both, both.ub(), both.dl(), both.du()),
        (U2::default(), i, n, 1, 2)
    );
    shows_in_range(both, i, U2::default(), n);
    // The other way round gives the same proof.
    let high = i.below(n).unwrap();
    same_type(both, high.at_least(U2::default()).unwrap());
    // `i <= n` keeps the lower bound too.
    let le = low.at_most(n).unwrap();
    below(le, i, n.inc());
    same_type(le.lb(), U2::default());
    // `i > 1` on a proof that `i < n`.
    let gt = high.above(U1::default()).unwrap();
    shows_in_range(gt, i, U2::default(), n);
    // A check that fails gives nothing.
    assert!(low.below(U3::default()).is_none());
    assert!(high.at_least(U4::default()).is_none());
}

#[test]
#[entype]
fn a_rewrite_carries_a_proof_over() {
    let a = entype!({ 2 });
    let b = entype!({ 2 });
    let n = entype!({ 5 });
    let b_lt_n = b.below(n).unwrap();
    let twice_b_le_n = b.nat_add(b).at_most(n).unwrap();
    let a_lt_n = a.below(n).unwrap();
    let index_lt_b = 1usize.below(b).unwrap();
    let a_lt_n_again = if_equal(a, b, |rw| {
        // `b` becomes `a` in each number, and in sums.
        below(rw.in_range(b_lt_n), a, n);
        below(rw.in_range(twice_b_le_n), U2::default().nat_mul(a), n.inc());
        // A proof without `b` keeps its types, and a `usize` stays.
        below(rw.in_range(a_lt_n), a, n);
        below(rw.in_range(index_lt_b), 1usize, a);
        // An `Inf` bound stays as it is.
        below(rw.in_range(b.at_least(U1::default()).unwrap()), a, Inf);
        // The new proof keeps to the block of its labels, not the callback.
        rw.in_range(b_lt_n)
    })
    .unwrap();
    below(a_lt_n_again, a, n);
    assert_eq!((a_lt_n_again.dl(), a_lt_n_again.du()), (2, 3));
}

#[cfg(feature = "alloc")]
#[test]
#[entype]
fn a_usize_side_is_checked_by_its_value() {
    use entype::array::Array;
    use entype::iter::{FixedIterator, range};
    {
        let n = entype!({ 4 });
        let m = entype!({ 6 });
        let a: Array<_, u32> = range(Z, n).map(|i| i as u32 * 10).collect();
        let b: Array<_, u32> = range(Z, m).map(|i| i as u32).collect();

        // An index from outside, checked once, then used with no bounds check.
        let i: usize = 3;
        let p = i.below(n).unwrap();
        assert_eq!((a[p], *p, p.ub()), (30, 3, n));
        assert!(4usize.below(n).is_none());
        assert!(4usize.at_most(n).is_some());
        assert!(5usize.at_most(n).is_none());

        // It chains through the number it shares: `3 < n < m`, so `3 < m`.
        let nm = n.below(m).unwrap();
        assert_eq!(b[p.transit(nm)], 3);

        // On the right too.
        assert!(n.below(9usize).is_some());
    };
}

// ---------------------------------------------------------------------------
// What takes evidence: `take`, `skip`, `range`, `split_at`, `position` and
// indexing
// ---------------------------------------------------------------------------

#[cfg(feature = "alloc")]
mod taking_evidence {
    use super::*;
    use entype::array::Array;
    use entype::iter::{FixedIterator, IntoFixedIterator, indices, range};

    #[test]
    #[entype]
    fn take_takes_a_proof_checked_at_run_time() {
        let i = entype!({ 2 });
        let n = entype!({ 5 });
        let a: Array<_, usize> = range(Z, n).map(|x| x * 10).collect();

        // `take` counts `i`, with `i <= n` or `i < n` checked.
        let p = i.at_most(n).unwrap();
        let head: Array<_, _> = a.fixed_iter().take(p).copied().collect();
        same_type(head.dim(), i);
        assert_eq!(*head, [0, 10]);
        let q = i.below(n).unwrap();
        same_type(a.fixed_iter().take(q).count(), i);
        // From the back too.
        let back: Array<_, usize> = a.fixed_iter().take(p).copied().rev().collect();
        assert_eq!(*back, [10, 0]);
        // The whole count.
        let all = n.at_most(n).unwrap();
        assert_eq!(a.fixed_iter().take(all).count().value(), 5);
    }

    #[test]
    #[entype]
    fn skip_range_and_split_at_take_typed_evidence() {
        let m = entype!({ 2 });
        let n = entype!({ 3 });
        let len = m.nat_add(n).nat_add(U1::default());
        let a: Array<_, usize> = range(Z, len).map(|x| x * 10).collect();
        // `0 <= m < m + n + 1` by the types, so `len - m` is `n + 1`.
        let p = InRange::by_types(Z, m, len);

        let tail: Array<_, usize> = a.fixed_iter().skip(p).copied().collect();
        let r: Array<_, usize> = range(p, len).collect();
        same_type(tail.dim(), r.dim());
        same_type(tail.dim(), n.nat_add(U1::default()));
        assert_eq!((&**tail, &**r), (&[20, 30, 40, 50][..], &[2, 3, 4, 5][..]));
        // One type, so they zip with no check.
        let pairs: Array<_, _> = tail
            .into_fixed_iter()
            .zip_exact(r.into_fixed_iter())
            .collect();
        assert_eq!((**pairs)[3], (50, 5));
        // From the back too.
        let back: Array<_, usize> = a.fixed_iter().skip(p).copied().rev().collect();
        assert_eq!(*back, [50, 40, 30, 20]);

        let (head, rest) = a.split_at(p);
        same_type(head.dim(), m);
        assert_eq!((&**head, rest.len()), (&[0, 10][..], 4));
    }

    #[test]
    #[entype]
    fn take_skip_and_range_still_take_numbers_the_types_order() {
        let m = entype!({ 2 });
        let n = entype!({ 3 });
        let a: Array<_, usize> = range(Z, m.nat_add(n)).collect();
        // `m <= m + n`, so no proof is needed, and `skip` counts `n`.
        same_type(a.fixed_iter().take(m).count(), m);
        same_type(a.fixed_iter().skip(m).count(), n);
        same_type(range(m, m.nat_add(n)).count(), n);
        same_type(range(U2::default(), U5::default()).count(), U3::default());
    }

    #[test]
    #[entype]
    fn position_proves_its_index_is_in_range() {
        {
            let n = entype!({ 4 });
            let keys: Array<_, u32> = range(Z, n).map(|i| i as u32 * 10).collect();
            let mut values: Array<_, char> =
                range(Z, n).map(|i| (b'a' + i as u8) as char).collect();

            let at = keys.fixed_iter().position(|&k| k == 20).unwrap();
            assert_eq!((*at, at.dl(), at.du()), (2, 2, 2));
            assert_eq!(values[at], 'c');
            values[at] = 'z';
            assert_eq!(*values, ['a', 'b', 'z', 'd']);
            // The first match, and none.
            assert_eq!(*keys.fixed_iter().position(|&k| k >= 10).unwrap(), 1);
            assert!(keys.fixed_iter().position(|&k| k == 5).is_none());

            // Below `n`, so below `n + 1`, by the types or by a chain.
            let longer: Array<_, u32> = range(Z, n.nat_add(U1::default()))
                .map(|i| i as u32)
                .collect();
            assert_eq!(longer[at], 2);
            let wider = n.below(n.nat_add(U1::default())).unwrap();
            assert_eq!(longer[at.transit(wider)], 2);
        };

        // A static count needs no annotation.
        let a: Array<U3, i32> = range(Z, U3::default()).map(|i| i as i32 - 1).collect();
        let at = a.fixed_iter().position(|&x| x == 0).unwrap();
        assert_eq!(a[at], 0);
    }

    #[test]
    #[entype]
    fn indices_give_each_index_as_a_proof() {
        {
            let n = entype!({ 4 });
            let a: Array<_, u32> = range(Z, n).map(|i| i as u32).collect();
            let b: Array<_, u32> = range(Z, n).map(|i| 10 * i as u32).collect();
            let mut out: Array<_, u32> = range(Z, n).map(|_| 0).collect();

            // The count is `n`, and each item a proof that its index is below
            // it.
            same_type(indices(n).count(), n);
            for i in indices(n) {
                below(i, *i, n);
                assert_eq!((i.lb(), i.dl() + i.du()), (U0::default(), 4));
                out[i] = a[i] + b[i];
            }
            assert_eq!(*out, [0, 11, 22, 33]);

            // From the back, and zipped with the elements.
            let back: Vec<usize> = indices(n).rev().map(|i| *i).into_iter().collect();
            assert_eq!(back, [3, 2, 1, 0]);
            let pairs: Array<_, (usize, u32)> = indices(n)
                .zip_exact(b.fixed_iter())
                .map(|(i, &x)| (*i, x))
                .collect();
            assert_eq!((**pairs)[3], (3, 30));
        };

        // A static count.
        let c: Array<U3, char> = range(Z, U3::default())
            .map(|i| (b'a' + i as u8) as char)
            .collect();
        let word: String = indices(U3::default()).map(|i| c[i]).into_iter().collect();
        assert_eq!(word, "abc");
        assert_eq!(indices(U0::default()).count().value(), 0);
    }

    #[test]
    #[entype]
    fn an_array_takes_evidence_as_an_index() {
        // A static index below a static length.
        let mut a: Array<U5, i32> = range(Z, U5::default()).map(|i| i as i32).collect();
        assert_eq!(a[U3::default()], 3);
        a[U4::default()] = 40;
        assert_eq!(*a, [0, 1, 2, 3, 40]);
        // Plain indices go through the slice, on purpose.
        assert_eq!(((**a)[0], &(**a)[1..3]), (0, &[1, 2][..]));

        {
            let i = entype!({ 1 });
            let n = entype!({ 3 });
            // `i < i + 1` by the types.
            let b: Array<_, usize> = range(Z, i.nat_add(U1::default())).collect();
            assert_eq!(b[i], 1);
            // A proof checked at run time.
            let mut c: Array<_, usize> = range(Z, n).map(|x| x * 100).collect();
            let p = i.below(n).unwrap();
            assert_eq!(c[p], 100);
            c[p] += 1;
            assert_eq!(c[p], 101);
            // A proof with a lower bound indexes too.
            let low = i.at_least(U1::default()).unwrap();
            let q = low.below(n).unwrap();
            assert_eq!(c[q], 101);
        };
    }
}
