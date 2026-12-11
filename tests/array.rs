//! Chaining and zipping arrays whose lengths are computed numbers.
#![cfg(all(feature = "alloc", feature = "macros"))]

use entype::algebra::*;
use entype::array::*;
use entype::entype;
use entype::iter::{FixedIterator, IntoFixedIterator, empty, range};
use entype::nat::*;

fn same_type<T>(_: T, _: T) {}

#[test]
#[entype]
fn zipping_proved_equal_lengths_needs_no_check() {
    let r = entype!(2);
    let c = entype!(3);

    // `r + c` and `c + r` normalise to one type, so `zip_exact` takes them.
    let a: Array<_, i32> = range(Z, r.nat_add(c)).map(|i| i as i32).collect();
    let b: Array<_, i32> = range(Z, c.nat_add(r)).map(|i| (i * 10) as i32).collect();
    let zipped: Array<_, _> = a.into_fixed_iter().zip_exact(b.into_fixed_iter()).collect();
    assert_eq!(zipped.len(), 5);
    assert_eq!(
        zipped.iter().copied().collect::<Vec<_>>(),
        [(0, 0), (1, 10), (2, 20), (3, 30), (4, 40)]
    );
}

#[test]
#[entype]
fn chaining_adds_the_lengths_in_the_type() {
    let r = entype!(2);
    let c = entype!(3);
    let a: Array<_, i32> = range(Z, r).map(|i| i as i32).collect();
    let b: Array<_, i32> = range(Z, c).map(|i| (i as i32) + 100).collect();
    let joined = a.append(b);
    assert_eq!(joined.len(), 5);
    // The joined length is `r + c`, which zips with `c + r` without a check.
    let other: Array<_, i32> = range(Z, c.nat_add(r)).map(|i| i as i32).collect();
    let pairs: Array<_, _> = joined
        .into_fixed_iter()
        .zip_exact(other.into_fixed_iter())
        .collect();
    assert_eq!(pairs[4], (102, 4));
}

#[test]
#[entype]
fn a_mutable_borrow_iterates_and_mutates() {
    // Static length: the elements are inline, and iterate as a slice.
    let mut v: Array<U5, i32> = range(Z, <U5>::default()).map(|i| i as i32).collect();
    for cell in &mut v {
        *cell *= 10;
    }
    assert_eq!(v.iter().copied().collect::<Vec<_>>(), [0, 10, 20, 30, 40]);

    // The slice's `iter_mut` agrees with the `IntoIterator` impl.
    for (i, cell) in v.iter_mut().enumerate() {
        *cell += i as i32;
    }
    assert_eq!(v.iter().copied().collect::<Vec<_>>(), [0, 11, 22, 33, 44]);

    // Runtime length: a slice iterator.
    {
        let n = entype!(4);
        let mut d: Array<_, i32> = range(Z, n).map(|i| i as i32).collect();
        for cell in &mut d {
            *cell += 100;
        }
        assert_eq!(d.iter().copied().collect::<Vec<_>>(), [100, 101, 102, 103]);
    };

    // Zero elements iterates zero times rather than panicking.
    let mut empty: Array<U0, i32> = empty().collect();
    assert_eq!(empty.iter_mut().count(), 0);

    // Order matches indexing, which is the property the `Chain` nesting has to
    // preserve across the octal `Halves`/`Snoc` boundaries.
    let mut nine: Array<U9, usize> = range(Z, <U9>::default()).map(|_| 0).collect();
    for (i, cell) in nine.iter_mut().enumerate() {
        *cell = i;
    }
    assert_eq!(
        nine.iter().copied().collect::<Vec<_>>(),
        [0, 1, 2, 3, 4, 5, 6, 7, 8]
    );
}

#[test]
#[entype]
fn an_array_of_runtime_length_indexes_like_a_slice() {
    let rows = entype!(5);
    let mut v: Array<_, i32> = range(Z, rows).map(|i| (i as i32) * 10).collect();

    // A single element, and a range — the whole `SliceIndex` family.
    assert_eq!(v[0], 0);
    assert_eq!(v[4], 40);
    assert_eq!(&v[1..3], &[10, 20]);
    assert_eq!(&v[..2], &[0, 10]);
    assert_eq!(&v[3..], &[30, 40]);
    assert_eq!(&v[..], &[0, 10, 20, 30, 40]);

    v[1] = 99;
    assert_eq!(v[1], 99);
    v[2..4].sort_unstable();
    assert_eq!(&v[..], &[0, 99, 20, 30, 40]);
}

#[test]
#[should_panic(expected = "index out of bounds")]
#[entype]
fn indexing_past_the_end_panics_like_a_slice() {
    let rows = entype!(2);
    let v: Array<_, i32> = range(Z, rows).map(|i| i as i32).collect();
    let _ = v[5];
}

#[test]
fn an_array_can_hold_references() {
    let words = [String::from("ab"), String::from("c")];
    let borrowed: Array<U2, &String> = range(Z, <U2>::default()).map(|i| &words[i]).collect();
    assert_eq!(borrowed.iter().map(|w| w.len()).sum::<usize>(), 3);
}

#[test]
fn reverse_moves_elements_without_clone() {
    #[derive(Debug, PartialEq)]
    struct NoClone(u8);
    let a: Array<U3, NoClone> = range(Z, <U3>::default())
        .map(|i| NoClone(i as u8))
        .collect();
    // In place, through the slice: elements move, and none is cloned.
    let mut r = a;
    r.reverse();
    assert_eq!(r.iter().map(|x| x.0).collect::<Vec<_>>(), [2, 1, 0]);
}

/// Each element of the slice is the very element the storage tree holds at
/// that index, so the slice view matches the tree's own order and layout.
fn slice_is_the_storage<D: entype::nat::Nat>(a: &mut Array<D, u32>) {
    let n = a.len();
    assert_eq!((**a).len(), n);
    for i in 0..n {
        assert!(
            core::ptr::eq(&a[i], a.get(i).unwrap()),
            "element {i} of {n}"
        );
        assert_eq!(a[i], i as u32);
    }
    // Writes through the slice are writes to the storage.
    for x in a.iter_mut() {
        *x += 1000;
    }
    a[..].reverse();
    for i in 0..n {
        assert_eq!(*a.get(i).unwrap(), (n - 1 - i) as u32 + 1000);
    }
}

#[test]
fn a_static_array_derefs_to_its_elements() {
    macro_rules! each {
        ($($n:ty),*) => {$(
            let mut a: Array<$n, u32> = range(Z, <$n>::default()).map(|i| i as u32).collect();
            slice_is_the_storage(&mut a);
        )*};
    }
    // Every digit at each place, so `Empty`, `Halves` and `Snoc` all mix.
    each!(
        U0, U1, U2, U7, U8, U9, U15, U16, U17, U31, U33, U56, U63, U64
    );
    each!(
        entype::nat::Static!(100),
        entype::nat::Static!(513),
        entype::nat::Static!(4095)
    );
}

#[test]
#[entype]
fn a_run_time_array_derefs_to_its_elements() {
    let n = entype!(5);
    let m = entype!(3);
    let mut a = range(Z, n).map(|i| i as u32).collect();
    slice_is_the_storage(&mut a);
    // A `Poly` length too.
    let mut b = range(Z, n.nat_add(m)).map(|i| i as u32).collect();
    slice_is_the_storage(&mut b);
}

#[test]
fn an_array_works_where_a_slice_does() {
    fn total(xs: &[i32]) -> i32 {
        xs.iter().sum()
    }
    let mut a: Array<U5, i32> = range(Z, <U5>::default())
        .map(|i| [3, 1, 4, 1, 5][i])
        .collect();
    assert_eq!(total(&a), 14);
    assert!(a.contains(&4));
    assert_eq!(&a[1..3], [1, 4]);
    a.sort();
    assert_eq!(*a, [1, 1, 3, 4, 5]);
    a[0] = 9;
    // `first` is the array's own, proven by `U5`: no `Option`.
    assert_eq!(*a.first(), 9);
    assert_eq!(a[..].first(), Some(&9));
    assert_eq!(*a.last(), 5);

    // Elements of zero size.
    let unit: Array<U3, ()> = range(Z, <U3>::default()).map(|_| ()).collect();
    assert_eq!(unit.len(), 3);
    assert_eq!(*unit, [(), (), ()]);
}

#[test]
#[entype]
fn a_boxed_array_matches_a_collected_one() {
    macro_rules! each {
        ($($n:ty),*) => {$(
            let boxed = Array::from_fn_with_boxed(<$n>::default(), |i| i as u32 * 3);
            let collected: Array<$n, u32> =
                range(Z, <$n>::default()).map(|i| i as u32 * 3).collect();
            assert_eq!(*boxed, collected);
        )*};
    }
    // Every digit at each place, as for the slice view.
    each!(U0, U1, U7, U8, U9, U15, U63, U64, entype::nat::Static!(513));

    // A run-time length: a label, and the `Poly` a sum gives.
    {
        let n = entype!(5);
        let m = entype!(3);
        let one = Array::from_fn_with_boxed(n, |i| i * 2);
        assert_eq!(one[..], [0, 2, 4, 6, 8]);
        let sum = Array::from_fn_with_boxed(n.nat_add(m), |i| i);
        assert_eq!(sum.len(), 8);
        assert_eq!(sum[7], 7);
    };
}

#[test]
fn a_panic_while_boxing_drops_what_was_built() {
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
    let result = catch_unwind(AssertUnwindSafe(|| {
        Array::from_fn_with_boxed(<U9>::default(), |i| {
            assert!(i < 5, "the sixth element fails");
            Counted(drops.clone())
        })
    }));
    assert!(result.is_err());
    // The five built before the panic are dropped, once each.
    assert_eq!(drops.get(), 5);

    // A finished array drops each element once.
    drops.set(0);
    drop(Array::from_fn_with_boxed(<U9>::default(), |_| {
        Counted(drops.clone())
    }));
    assert_eq!(drops.get(), 9);
}

#[test]
#[cfg_attr(miri, ignore)]
fn a_boxed_static_array_can_outgrow_the_stack() {
    // 16 MiB of elements, built on a thread with a 1 MiB stack.
    type N = entype::nat::Static!(2097152);
    let sum = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let a = Array::from_fn_with_boxed(N::default(), |i| i as u64);
            a.iter().sum::<u64>()
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(sum, 2097152 * 2097151 / 2);
}

#[test]
#[entype]
fn an_array_keeps_its_length_once() {
    use core::mem::{size_of, size_of_val};
    // A static array is only its elements.
    assert_eq!(size_of::<Array<U3, u8>>(), 3);

    {
        let n = entype!(5);
        let m = entype!(3);
        let a: Array<_, usize> = range(Z, n).map(|i| i).collect();
        // A run-time array is only its boxed slice: `dim` reads the number
        // back off the slice's length.
        assert_eq!(size_of_val(&a), size_of::<Box<[usize]>>());
        let n2 = a.dim();
        same_type(n2, n);
        assert_eq!(n2.value(), 5);
        // A `Poly` length reads back too, through every way of building.
        let b = Array::from_fn_with_boxed(n.nat_add(m), |i| i);
        assert_eq!(b.dim().value(), 8);
        let c = a.append(*b);
        assert_eq!(c.dim().value(), 13);
        let (rest, last) = c.push(99).pop();
        assert_eq!((rest.dim().value(), last), (13, 99));
    };
}
