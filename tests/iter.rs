//! Iterators whose length is a number: the adapters keep the count in the
//! type, `collect` builds an `Array` of it, and `IntoIterator` counts.
#![cfg(all(feature = "alloc", feature = "macros"))]

use entype::algebra::*;
use entype::array::Array;
use entype::entype;
use entype::iter::{
    Counted, DoubleEndedFixedIterator, Fixed, FixedIterator, IntoFixedIterator, empty, indices,
    indices_in, once, range, repeat, repeat_with, successors,
};
use entype::nat::Nat;

fn same_type<T>(_: T, _: T) {}

#[test]
#[entype]
fn zip_exact_pairs_items_of_one_count() {
    let n = entype!(4);
    let a: Array<_, _> = range(Z, n).map(|i| i).collect();
    let b: Array<_, _> = range(Z, n).map(|i| i * 10).collect();
    let zipped = a
        .fixed_iter()
        .zip_exact(b.fixed_iter())
        .map(|(x, y)| (*x, *y));
    same_type(zipped.count(), n);
    let pairs: Array<_, _> = zipped.collect();
    same_type(pairs.dim(), n);
    assert_eq!(
        pairs.iter().copied().collect::<Vec<_>>(),
        [(0, 0), (1, 10), (2, 20), (3, 30)]
    );
}

#[test]
#[entype]
fn zip_stops_at_the_shorter_and_its_count_is_the_minimum() {
    {
        let n = entype!(2);
        let short: Array<_, _> = range(Z, n).map(|i| i).collect();
        let long: Array<_, _> = range(Z, n.nat_add(U1::default())).map(|i| i * 10).collect();
        // `n <= n + 1` whatever `n` is, so the minimum is `n`.
        let zipped = short.into_fixed_iter().zip(long.into_fixed_iter());
        same_type(zipped.count(), n);
        let pairs: Array<_, _> = zipped.collect();
        assert_eq!(pairs.iter().copied().collect::<Vec<_>>(), [(0, 0), (1, 10)]);
    };

    let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    let b: Array<U5, i32> = range(Z, <U5>::default()).map(|i| 10 * i as i32).collect();
    let zipped: Array<U3, (i32, i32)> = a.into_fixed_iter().zip(b.into_fixed_iter()).collect();
    assert_eq!(
        zipped.iter().copied().collect::<Vec<_>>(),
        [(0, 0), (1, 10), (2, 20)]
    );
    // From the back, the longer side's extra items are dropped first.
    let back: Array<U3, (i32, i32)> = a.into_fixed_iter().zip(b.into_fixed_iter()).rev().collect();
    assert_eq!(
        back.iter().copied().collect::<Vec<_>>(),
        [(2, 20), (1, 10), (0, 0)]
    );
}

#[test]
fn zip_zip_exact_and_chain_take_what_turns_into_a_fixed_iterator() {
    let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    let b: Array<U3, i32> = range(Z, <U3>::default()).map(|i| 10 * i as i32).collect();

    // `&Array` gives references, as `fixed_iter` does.
    let pairs: Array<U3, (&i32, &i32)> = a.fixed_iter().zip(&b).collect();
    assert_eq!(pairs[..], [(&0, &0), (&1, &10), (&2, &20)]);
    let pairs: Array<U3, (&i32, &i32)> = a.fixed_iter().zip_exact(&b).collect();
    assert_eq!(pairs[..], [(&0, &0), (&1, &10), (&2, &20)]);

    // An `Array` gives its elements.
    let both: Array<U6, i32> = a.into_fixed_iter().chain(b).collect();
    assert_eq!(both[..], [0, 1, 2, 0, 10, 20]);
}

#[test]
#[entype]
fn chain_adds_the_counts() {
    let a: Array<U2, i32> = range(Z, <U2>::default()).map(|i| i as i32).collect();
    let b: Array<U3, i32> = range(Z, <U3>::default()).map(|i| 10 + i as i32).collect();
    let both: Array<U5, i32> = a.into_fixed_iter().chain(b.into_fixed_iter()).collect();
    assert_eq!(both.iter().copied().collect::<Vec<_>>(), [0, 1, 10, 11, 12]);
    let back: Array<U5, i32> = a
        .into_fixed_iter()
        .chain(b.into_fixed_iter())
        .rev()
        .collect();
    assert_eq!(back.iter().copied().collect::<Vec<_>>(), [12, 11, 10, 1, 0]);

    // With run-time counts, the sum is a polynomial in the labels.
    {
        let m = entype!(2);
        let n = entype!(1);
        let a: Array<_, _> = range(Z, m).map(|i| i).collect();
        let b: Array<_, _> = range(Z, n).map(|i| 100 + i).collect();
        let chained = a.into_fixed_iter().chain(b.into_fixed_iter());
        same_type(chained.count(), m.nat_add(n));
        let joined: Array<_, _> = chained.collect();
        assert_eq!(joined.iter().copied().collect::<Vec<_>>(), [0, 1, 100]);
    };
}

#[test]
fn map_cloned_copied_and_rev_keep_the_count() {
    let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    let doubled: Array<U3, i32> = a.into_fixed_iter().map(|x| x * 2).collect();
    assert_eq!(doubled.iter().copied().collect::<Vec<_>>(), [0, 2, 4]);

    let copied: Array<U3, i32> = a.fixed_iter().copied().collect();
    assert_eq!(copied, a);
    let cloned: Array<U3, i32> = a.fixed_iter().cloned().collect();
    assert_eq!(cloned, a);

    let reversed: Array<U3, i32> = a.fixed_iter().rev().copied().collect();
    assert_eq!(reversed.iter().copied().collect::<Vec<_>>(), [2, 1, 0]);
    let reversed: Array<U3, i32> = a.into_fixed_iter().rev().collect();
    assert_eq!(reversed.iter().copied().collect::<Vec<_>>(), [2, 1, 0]);
}

#[test]
fn fixed_iter_mut_changes_the_elements() {
    let mut a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    for x in a.fixed_iter_mut() {
        *x *= 10;
    }
    assert_eq!(a.iter().copied().collect::<Vec<_>>(), [0, 10, 20]);
}

#[test]
fn next_unchecked_yields_items_within_the_count() {
    let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    let mut it = a.into_fixed_iter();
    // SAFETY: three calls, and the count is 3.
    let items = unsafe {
        [
            it.next_unchecked(),
            it.next_unchecked(),
            it.next_unchecked(),
        ]
    };
    assert_eq!(items, [0, 1, 2]);
}

#[test]
#[entype]
fn enumerate_pairs_each_item_with_its_index() {
    {
        let n = entype!(3);
        let a: Array<_, _> = range(Z, n).map(|i| i * 10).collect();
        for (i, x) in a.fixed_iter().copied().enumerate() {
            assert_eq!(a[i], x);
        }
        // The count stays `n`, so the pairs still collect.
        let indexed: Array<_, _> = a.fixed_iter().enumerate().collect();
        assert_eq!(indexed[2], (2, &20));
    };

    // With a static count too, and from the back.
    let b: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32 * 10).collect();
    let indexed: Array<U3, (usize, i32)> = b.into_fixed_iter().enumerate().rev().collect();
    assert_eq!(*indexed, [(2, 20), (1, 10), (0, 0)]);
}

#[test]
#[entype]
fn indexed_gives_each_index_as_a_proof() {
    {
        let n = entype!(3);
        let a: Array<_, _> = range(Z, n).map(|i| i * 10).collect();
        let b: Array<_, _> = range(Z, n).map(|i| i + 1).collect();
        // Each index is a proof that it is below `n`: it indexes any array of
        // length `n`, with no check.
        for (i, x) in a.fixed_iter().indexed() {
            assert_eq!((a[i], b[i]), (*x, *i + 1));
            assert_eq!((i.dl(), i.du()), (*i, 3 - *i));
        }
        // The count stays `n`.
        let it = a.fixed_iter().indexed();
        same_type(it.count(), n);
        let pairs: Array<_, _> = it.collect();
        assert_eq!(*pairs[2].0, 2);
    };

    // With a static count too, and from the back.
    let c: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32 * 10).collect();
    let back: Vec<(usize, i32)> = c
        .fixed_iter()
        .indexed()
        .rev()
        .map(|(i, x)| (*i, c[i] + *x))
        .into_iter()
        .collect();
    assert_eq!(back, [(2, 40), (1, 20), (0, 0)]);
}

#[test]
#[entype]
fn indices_in_gives_each_number_as_a_proof() {
    {
        let n = entype!(2);
        let m = entype!(3);
        let a: Array<_, _> = range(Z, n + m).map(|i| i * 10).collect();
        let r = indices_in(n, n + m);
        same_type(r.count(), m);
        // Each proof is `n <= i < n + m`, and indexes `a` with no check.
        let seen: Vec<_> = r
            .map(|i| {
                assert_eq!((i.lb(), i.ub(), i.dl(), i.du()), (n, n + m, *i - 2, 5 - *i));
                (*i, a[i])
            })
            .into_iter()
            .collect();
        assert_eq!(seen, [(2, 20), (3, 30), (4, 40)]);
        // From zero, it gives what `indices` gives.
        let from_zero: Vec<usize> = indices_in(Z, n).map(|i| *i).into_iter().collect();
        assert_eq!(from_zero, [0, 1]);
    };

    // With static bounds too, and from the back.
    let b: Array<U5, i32> = range(Z, <U5>::default()).map(|i| i as i32).collect();
    let back: Vec<(usize, i32)> = indices_in(<U2>::default(), <U5>::default())
        .rev()
        .map(|i| (*i, b[i]))
        .into_iter()
        .collect();
    assert_eq!(back, [(4, 4), (3, 3), (2, 2)]);
    assert_eq!(
        indices_in(<U3>::default(), <U3>::default())
            .into_iter()
            .count(),
        0
    );
}

#[test]
fn scan_threads_a_state() {
    let a: Array<U4, i32> = range(Z, <U4>::default()).map(|i| i as i32 + 1).collect();
    let running: Array<U4, i32> = a
        .into_fixed_iter()
        .scan(0, |sum, x| {
            *sum += x;
            *sum
        })
        .collect();
    assert_eq!(running.iter().copied().collect::<Vec<_>>(), [1, 3, 6, 10]);
}

#[test]
#[entype]
fn take_and_skip_split_the_count() {
    let a: Array<U5, i32> = range(Z, <U5>::default()).map(|i| i as i32).collect();
    let head: Array<U2, i32> = a.into_fixed_iter().take(U2::default()).collect();
    let tail: Array<U3, i32> = a.into_fixed_iter().skip(U2::default()).collect();
    assert_eq!(head.iter().copied().collect::<Vec<_>>(), [0, 1]);
    assert_eq!(tail.iter().copied().collect::<Vec<_>>(), [2, 3, 4]);
    // Taking the whole count gives them all; taking more does not compile.
    let all: Array<U5, i32> = a.into_fixed_iter().take(U5::default()).collect();
    assert_eq!(all, a);
    // From the back, `take` drops the items past `n` first.
    let head_back: Array<U2, i32> = a.into_fixed_iter().take(U2::default()).rev().collect();
    assert_eq!(head_back.iter().copied().collect::<Vec<_>>(), [1, 0]);
    let tail_back: Array<U3, i32> = a.into_fixed_iter().skip(U2::default()).rev().collect();
    assert_eq!(tail_back.iter().copied().collect::<Vec<_>>(), [4, 3, 2]);

    {
        let m = entype!(2);
        let n = entype!(3);
        let a: Array<_, _> = range(Z, m.nat_add(n)).map(|i| i).collect();
        // `m <= m + n` whatever the values, so `take(m)` has count `m`, and
        // `skip(m)` leaves exactly `n`.
        let head: Array<_, _> = a.fixed_iter().take(m).copied().collect();
        let tail: Array<_, _> = a.fixed_iter().skip(m).copied().collect();
        same_type(head.dim(), m);
        same_type(tail.dim(), n);
        assert_eq!(head.iter().copied().collect::<Vec<_>>(), [0, 1]);
        assert_eq!(tail.iter().copied().collect::<Vec<_>>(), [2, 3, 4]);
    };
}

#[test]
fn into_iterator_counts_and_then_returns_none() {
    let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    let mut it = a
        .into_fixed_iter()
        .zip_exact(a.into_fixed_iter())
        .into_iter();
    assert_eq!(it.len(), 3);
    assert_eq!(it.next(), Some((0, 0)));
    assert_eq!(it.size_hint(), (2, Some(2)));
    assert_eq!(it.next_back(), Some((2, 2)));
    assert_eq!(it.next(), Some((1, 1)));
    assert_eq!(it.next(), None);
    assert_eq!(it.next_back(), None);

    let mut total = 0;
    for (x, y) in a.into_fixed_iter().zip_exact(a.into_fixed_iter()) {
        total += x * y;
    }
    assert_eq!(total, 5);
}

#[test]
fn count_and_is_empty() {
    let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    let empty: Array<U0, i32> = range(Z, <U0>::default()).map(|_| 0).collect();
    same_type(a.fixed_iter().count(), U3::default());
    assert_eq!(a.fixed_iter().count().value(), a.len());
    assert!(!a.fixed_iter().is_empty());
    assert!(empty.fixed_iter().is_empty());
}

#[test]
#[entype]
fn entype_iter_labels_the_count_of_an_exact_size_iterator() {
    let total = {
        let letters = entype!(iter vec!['a', 'b', 'c']);
        let numbers = entype!(iter 10..13);
        // Two bound iterators get two labels, so `zip_exact` does not take the
        // two together, but each takes what is built at its own count.
        let n = letters.count();
        assert_eq!(n.value(), 3);
        let indices: Array<_, _> = range(Z, n).map(|i| i).collect();
        let pairs: Array<_, _> = letters.zip_exact(indices.into_fixed_iter()).collect();
        assert_eq!(
            pairs.iter().copied().collect::<Vec<_>>(),
            [('a', 0), ('b', 1), ('c', 2)]
        );

        // A `for` loop counts, as for any fixed iterator.
        let mut sum = 0;
        for x in numbers {
            sum += x;
        }
        sum
    };
    assert_eq!(total, 10 + 11 + 12);
}

#[test]
fn fixed_wraps_an_iterator_with_its_count() {
    let it = Fixed::new(0..4, U4::default());
    let squares: Array<U4, i32> = it.map(|x| x * x).collect();
    assert_eq!(squares.iter().copied().collect::<Vec<_>>(), [0, 1, 4, 9]);
}

/// An `ExactSizeIterator` whose `len` says more than it yields.
struct Liar(usize);

impl Iterator for Liar {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        (self.0 > 0).then(|| {
            self.0 -= 1;
            self.0
        })
    }
}

impl ExactSizeIterator for Liar {
    fn len(&self) -> usize {
        self.0 + 1
    }
}

#[test]
#[should_panic(expected = "ran out")]
#[entype]
fn a_wrong_exact_size_panics_rather_than_build_a_short_array() {
    let liar = entype!(iter Liar(2));
    let _: Array<_, _> = liar.collect();
}

#[test]
#[entype]
fn collect_unzip_splits_pairs_into_two_arrays_of_the_count() {
    let n = entype!(3);
    let a: Array<_, _> = range(Z, n).map(|i| i).collect();
    let b: Array<_, _> = range(Z, n).map(|i| i * 10).collect();
    let (left, right): (Array<_, _>, Array<_, _>) = a
        .fixed_iter()
        .zip_exact(b.fixed_iter())
        .map(|(x, y)| (*x, *y))
        .collect_unzip();
    same_type(left.dim(), n);
    same_type(right.dim(), n);
    assert_eq!(left, a);
    assert_eq!(right, b);
}

/// Sums anything that turns into a `FixedIterator` of `u32`s that ends.
/// Generic code goes through `Counted`: `IntoIterator` is implemented per
/// type.
fn total<I: IntoFixedIterator<Item = u32, COUNT: Nat>>(items: I) -> u32 {
    Counted::new(items.into_fixed_iter()).sum()
}

/// Takes only what turns into a `FixedIterator` of three items.
fn count_of_three<I: IntoFixedIterator<COUNT = U3>>(items: I) -> usize {
    items.into_fixed_iter().count().value()
}

fn same_type_ref<T>(_: &T, _: &T) {}

#[test]
fn every_fixed_iterator_is_an_into_fixed_iterator() {
    let a: Array<U3, u32> = range(Z, <U3>::default()).map(|i| i as u32 + 1).collect();
    assert_eq!(total(a.fixed_iter().copied()), 6);
    assert_eq!(total(a.fixed_iter().copied().map(|x| x * 10)), 60);
    assert_eq!(count_of_three(a.fixed_iter()), 3);

    // A `FixedIterator` turns into itself.
    let it = a.fixed_iter().copied().rev();
    let again = IntoFixedIterator::into_fixed_iter(a.fixed_iter().copied().rev());
    same_type_ref(&it, &again);
    assert_eq!(again.into_iter().collect::<Vec<_>>(), [3, 2, 1]);
}

#[test]
#[entype]
fn into_iterator_goes_through_into_fixed_iterator() {
    let a: Array<U3, u32> = range(Z, <U3>::default()).map(|i| i as u32).collect();
    let mut seen = Vec::new();
    for x in a.fixed_iter().copied().skip(U1::default()) {
        seen.push(x);
    }
    assert_eq!(seen, [1, 2]);

    {
        let n = entype!(4);
        let b: Array<_, _> = range(Z, n).map(|i| i as u32).collect();
        assert_eq!(total(b.fixed_iter().copied()), 6);
        assert_eq!(b.fixed_iter().copied().into_iter().len(), 4);
    };
}

#[test]
fn sources_have_their_counts_in_the_type() {
    same_type(repeat('x').count(), Inf);
    let r: Array<U3, char> = repeat('x').take(U3::default()).collect();
    assert_eq!(r.iter().collect::<String>(), "xxx");
    same_type(once(1).count(), U1::default());
    same_type(empty::<i32>().count(), U0::default());
    assert_eq!(empty::<i32>().into_iter().next(), None);

    // `once` and `empty` change a count by one and by nothing.
    let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    let longer: Array<U4, i32> = a.into_fixed_iter().chain(once(9)).collect();
    assert_eq!(longer.iter().copied().collect::<Vec<_>>(), [0, 1, 2, 9]);
    let same: Array<U3, i32> = a.into_fixed_iter().chain(empty()).collect();
    assert_eq!(same.iter().copied().collect::<Vec<_>>(), [0, 1, 2]);
}

#[test]
#[entype]
fn range_counts_end_minus_start() {
    let r = range(U2::default(), U5::default());
    same_type(r.count(), U3::default());
    assert_eq!(r.clone().into_iter().collect::<Vec<_>>(), [2, 3, 4]);
    assert_eq!(r.rev().into_iter().collect::<Vec<_>>(), [4, 3, 2]);
    assert_eq!(range(U4::default(), U4::default()).into_iter().count(), 0);

    {
        let n = entype!(2);
        let m = entype!(3);
        // From 0 to `n`: count `n`. From `n` to `n + m`: count `m`.
        same_type(range(U0::default(), n).count(), n);
        same_type(range(n, n.nat_add(m)).count(), m);
        let a: Array<_, _> = range(Z, m).map(|i| i * 10).collect();
        let pairs: Array<_, _> = range(n, n.nat_add(m))
            .zip_exact(a.into_fixed_iter())
            .collect();
        assert_eq!(
            pairs.iter().copied().collect::<Vec<_>>(),
            [(2, 0), (3, 10), (4, 20)]
        );
    };
}

#[test]
fn flatten_multiplies_the_counts() {
    let rows: Array<U2, Array<U3, i32>> = range(Z, U2::default())
        .map(|r| {
            range(Z, U3::default())
                .map(|c| (r * 3 + c) as i32)
                .collect()
        })
        .collect();
    let cells: Array<U6, i32> = rows.into_fixed_iter().flatten().collect();
    assert_eq!(
        cells.iter().copied().collect::<Vec<_>>(),
        [0, 1, 2, 3, 4, 5]
    );
    let back: Array<U6, i32> = rows.into_fixed_iter().flatten().rev().collect();
    assert_eq!(back.iter().copied().collect::<Vec<_>>(), [5, 4, 3, 2, 1, 0]);

    // By reference: `&Array` is an `IntoFixedIterator` too.
    let refs: Array<U6, i32> = rows.fixed_iter().flatten().copied().collect();
    assert_eq!(refs, cells);

    let pairs: Array<U6, usize> = range(U0::default(), U3::default())
        .flat_map(|i| repeat(i).take(U2::default()))
        .collect();
    assert_eq!(
        pairs.iter().copied().collect::<Vec<_>>(),
        [0, 0, 1, 1, 2, 2]
    );
}

#[test]
fn flatten_from_both_ends_meets_in_the_middle() {
    // Every way of taking 2 * 3 items from the two ends gives each item once.
    let rows: Array<U2, Array<U3, i32>> = range(Z, U2::default())
        .map(|r| {
            range(Z, U3::default())
                .map(|c| (r * 3 + c) as i32)
                .collect()
        })
        .collect();
    for pattern in 0u32..64 {
        let mut it = rows.into_fixed_iter().flatten().into_iter();
        let (mut front, mut back) = (Vec::new(), Vec::new());
        for k in 0..6 {
            if pattern >> k & 1 == 0 {
                front.push(it.next().unwrap());
            } else {
                back.push(it.next_back().unwrap());
            }
        }
        assert_eq!(it.next(), None);
        back.reverse();
        front.extend(back);
        assert_eq!(front, [0, 1, 2, 3, 4, 5], "pattern {pattern:06b}");
    }
}

#[test]
#[entype]
fn flatten_a_run_time_number_of_rows() {
    let n = entype!(3);
    let rows: Array<_, Array<_, _>> = range(Z, n)
        .map(|r| range(Z, <U2>::default()).map(|c| r * 2 + c).collect())
        .collect();
    let cells: Array<_, _> = rows.into_fixed_iter().flatten().collect();
    assert_eq!(cells.len(), 6);
    assert_eq!(cells.dim().value(), 6);
    same_type(cells.dim(), n.nat_mul(U2::default()));
    assert_eq!(
        cells.iter().copied().collect::<Vec<_>>(),
        [0, 1, 2, 3, 4, 5]
    );
}

#[test]
fn collect_flatten_matches_flatten_then_collect() {
    let rows: Array<U2, Array<U3, i32>> = range(Z, U2::default())
        .map(|r| {
            range(Z, U3::default())
                .map(|c| (r * 3 + c) as i32)
                .collect()
        })
        .collect();
    let flat: Array<U6, i32> = rows.into_fixed_iter().collect_flatten();
    let flattened: Array<U6, i32> = rows.into_fixed_iter().flatten().collect();
    assert_eq!(flat, flattened);
}

#[test]
#[entype]
fn collect_flatten_takes_a_labeled_inner_count() {
    let n = entype!(3);
    let m = entype!(2);

    // Static outer, labeled inner: `2 * m`.
    let rows: Array<_, _> = range(Z, <U2>::default())
        .map(|r| range(Z, m).map(|c| r * 10 + c).collect::<Array<_, _>>())
        .collect();
    let cells: Array<_, _> = rows.into_fixed_iter().collect_flatten();
    same_type(cells.dim(), U2::default().nat_mul(m));
    assert_eq!(cells.iter().copied().collect::<Vec<_>>(), [0, 1, 10, 11]);

    // Both labeled: `n * m`.
    let rows: Array<_, _> = range(Z, n)
        .map(|r| range(Z, m).map(|c| r * 10 + c).collect::<Array<_, _>>())
        .collect();
    let cells: Array<_, _> = rows.into_fixed_iter().collect_flatten();
    same_type(cells.dim(), n.nat_mul(m));
    assert_eq!(cells.dim().value(), 6);
    assert_eq!(
        cells.iter().copied().collect::<Vec<_>>(),
        [0, 1, 10, 11, 20, 21]
    );

    // Through `map`: `repeat` with a labeled count.
    let cells: Array<_, _> = range(U0::default(), n)
        .map(|i| repeat(i).take(m))
        .collect_flatten();
    assert_eq!(
        cells.iter().copied().collect::<Vec<_>>(),
        [0, 0, 1, 1, 2, 2]
    );
}

#[test]
#[entype]
fn collect_flatten_of_nothing_is_empty() {
    let zero = entype!(0);
    let m = entype!(4);
    let none = entype!(0);
    // No outer items: the inner count is never read, and the length is 0.
    let rows: Array<_, Array<_, _>> = range(Z, zero)
        .map(|_| range(Z, m).map(|c| c).collect())
        .collect();
    let cells: Array<_, _> = rows.into_fixed_iter().collect_flatten();
    same_type(cells.dim(), zero.nat_mul(m));
    assert_eq!(cells.dim().value(), 0);
    assert!(cells.is_empty());
    // Statically no outer items.
    let rows: Array<_, Array<_, _>> = range(Z, <U0>::default())
        .map(|_| range(Z, m).map(|c| c).collect())
        .collect();
    assert!(
        rows.into_fixed_iter()
            .collect_flatten::<Array<_, _>>()
            .is_empty()
    );
    // Outer items, each empty.
    let rows: Array<_, Array<_, _>> = range(Z, <U3>::default())
        .map(|_| range(Z, none).map(|c| c).collect())
        .collect();
    let cells: Array<_, _> = rows.into_fixed_iter().collect_flatten();
    assert_eq!(cells.dim().value(), 0);
}

#[test]
#[entype]
fn repeat_with_calls_once_per_item_in_order() {
    let mut calls = 0;
    let squares: Array<U3, i32> = repeat_with(|| {
        calls += 1;
        calls * calls
    })
    .take(U3::default())
    .collect();
    assert_eq!(squares.iter().copied().collect::<Vec<_>>(), [1, 4, 9]);
    assert_eq!(calls, 3);
    same_type(repeat_with(|| 0).count(), Inf);
    same_type(repeat_with(|| 0).take(U5::default()).count(), U5::default());

    {
        let n = entype!(4);
        let m = entype!(2);
        let mut next = 0;
        let a: Array<_, _> = repeat_with(|| {
            next += 1;
            next
        })
        .take(n)
        .collect();
        same_type(a.dim(), n);
        assert_eq!(a.iter().copied().collect::<Vec<_>>(), [1, 2, 3, 4]);

        // As the rows of a `collect_flatten`: `n` rows of `m` fresh values.
        let mut k = 0;
        let grid: Array<_, _> = range(U0::default(), n)
            .map(|_| {
                repeat_with(|| {
                    k += 1;
                    k
                })
                .take(m)
                .collect::<Array<_, _>>()
            })
            .collect_flatten();
        assert_eq!(
            grid.iter().copied().collect::<Vec<_>>(),
            [1, 2, 3, 4, 5, 6, 7, 8]
        );
    };
}

/// A call that panics part way, its panic caught, ends the iterator: an
/// adapter such as `flatten` may have lost count of its items, so none comes
/// from it again. (`flatten` used to go on past its inner iterators' counts,
/// and `indices` then gave a proof that `usize::MAX` is below 2.)
#[test]
fn a_caught_panic_ends_the_iterator() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    let mut it = range(Z, U4::default())
        .map(|i| {
            if i != 0 {
                panic!("outer item {i}");
            }
            indices(U2::default())
        })
        .flatten()
        .into_iter();
    assert_eq!(it.next().map(|p| *p), Some(0));
    assert_eq!(it.next().map(|p| *p), Some(1));
    assert!(catch_unwind(AssertUnwindSafe(|| it.next_back())).is_err());
    assert!(it.next_back().is_none());
    assert!(it.next().is_none());
    assert_eq!(it.len(), 0);
}

#[test]
#[entype]
fn an_endless_iterator_gets_a_count_from_take_or_zip() {
    // `take` takes any number of items, labeled ones too.
    let n = entype!(3);
    let a: Array<_, char> = repeat('x').take(n).collect();
    same_type(a.dim(), n);
    assert!(!repeat('x').is_empty());

    // `zip` stops at the end of the one that ends, on either side.
    let b: Array<_, (usize, char)> = range(Z, n).zip(repeat('y')).collect();
    same_type(b.dim(), n);
    assert_eq!(b[..], [(0, 'y'), (1, 'y'), (2, 'y')]);
    let c: Array<U2, (char, usize)> = repeat('z').zip(range(Z, U2::default())).collect();
    assert_eq!(c[..], [('z', 0), ('z', 1)]);

    // Two that never end make one that never ends.
    let both = repeat(1).zip(successors(0, |x| x + 1));
    same_type(both.count(), Inf);
    let d: Array<U3, (i32, i32)> = both.take(U3::default()).collect();
    assert_eq!(d[..], [(1, 0), (1, 1), (1, 2)]);

    // The adapters that keep the count keep `Inf`.
    let e = successors(1u32, |x| x * 2).map(|x| x + 1).enumerate();
    same_type(e.count(), Inf);
    let e: Array<U3, (usize, u32)> = e.take(U3::default()).collect();
    assert_eq!(e[..], [(0, 2), (1, 3), (2, 5)]);
    let sums: Array<U4, u32> = repeat(1u32)
        .scan(0, |total, x| {
            *total += x;
            *total
        })
        .take(U4::default())
        .collect();
    assert_eq!(sums[..], [1, 2, 3, 4]);
}

#[test]
#[entype]
fn chain_and_skip_with_an_endless_iterator() {
    // A finite one, then an endless one: `3 + Inf` is `Inf`, and `take` pads.
    let a: Array<U3, u32> = range(Z, U3::default()).map(|i| i as u32 + 1).collect();
    let padded = a.into_fixed_iter().chain(repeat(0));
    same_type(padded.count(), Inf);
    let padded: Array<U5, u32> = padded.take(U5::default()).collect();
    assert_eq!(padded[..], [1, 2, 3, 0, 0]);

    // `skip` of any number leaves `Inf`.
    let n = entype!(2);
    let rest = successors(1u32, |x| x * 2).skip(n);
    same_type(rest.count(), Inf);
    let rest: Array<U3, u32> = rest.take(U3::default()).collect();
    assert_eq!(rest[..], [4, 8, 16]);
}

#[test]
fn successors_calls_succ_once_per_item() {
    let mut calls = 0;
    let a: Array<U4, u64> = successors(1u64, |&x| {
        calls += 1;
        x * 10
    })
    .take(U4::default())
    .collect();
    assert_eq!(a[..], [1, 10, 100, 1000]);
    assert_eq!(calls, 4);
}

/// The count of a `dyn FixedIterator` is in its type, as for any other.
fn count_of_dyn(it: &dyn FixedIterator<Item = u32, COUNT = U3>) -> usize {
    it.count().value()
}

#[test]
#[allow(unsafe_code)]
fn a_boxed_dyn_fixed_iterator_is_one_too() {
    let mut it: Box<dyn FixedIterator<Item = u32, COUNT = U3>> =
        Box::new(range(Z, U3::default()).map(|i| i as u32 * 10));
    assert_eq!(count_of_dyn(&*it), 3);
    assert!(!it.is_empty());
    let mut rest = Vec::new();
    // SAFETY: three calls, for a count of three, on a box not passed on.
    unsafe {
        rest.push(it.next_unchecked());
        rest.push(it.next_unchecked());
        rest.push(it.next_unchecked());
    }
    assert_eq!(rest, [0, 10, 20]);

    // The box itself is a `FixedIterator`, so the adapters take it.
    let it: Box<dyn FixedIterator<Item = u32, COUNT = U3>> =
        Box::new(range(Z, U3::default()).map(|i| i as u32));
    let a: Array<U3, u32> = it.map(|x| x + 1).collect();
    assert_eq!(a[..], [1, 2, 3]);

    // And a double-ended one from the back.
    let it: Box<dyn DoubleEndedFixedIterator<Item = usize, COUNT = U3>> =
        Box::new(range(Z, U3::default()));
    let a: Array<U3, usize> = it.rev().collect();
    assert_eq!(a[..], [2, 1, 0]);
}
