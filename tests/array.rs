//! Chaining and zipping arrays whose lengths are computed numbers.
#![cfg(all(feature = "alloc", feature = "macros"))]

use entype::algebra::*;
use entype::array::*;
use entype::entype;
use entype::iter::{FixedIterator, IntoFixedIterator, empty, range};
use entype::nat::*;

use core::mem::size_of;

fn same_type<T>(_: T, _: T) {}

#[test]
#[entype]
fn zipping_proved_equal_lengths_needs_no_check() {
    let r = entype!({ 2 });
    let c = entype!({ 3 });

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
    let r = entype!({ 2 });
    let c = entype!({ 3 });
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
    assert_eq!((**pairs)[4], (102, 4));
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
        let n = entype!({ 4 });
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
fn plain_indices_go_through_the_slice_on_purpose() {
    let rows = entype!({ 5 });
    let mut v: Array<_, i32> = range(Z, rows).map(|i| (i as i32) * 10).collect();

    // `v[..]` is the slice: a `usize` or a range indexes it, checked as for a
    // slice.
    assert_eq!((**v)[0], 0);
    assert_eq!((**v)[4], 40);
    assert_eq!(&(**v)[1..3], &[10, 20]);
    assert_eq!(&*v, &[0, 10, 20, 30, 40]);

    (**v)[1] = 99;
    (**v)[2..4].sort_unstable();
    assert_eq!(&*v, &[0, 99, 20, 30, 40]);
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
    assert_eq!((***a).len(), n);
    for i in 0..n {
        assert!(
            core::ptr::eq(&(***a)[i], (***a).get(i).unwrap()),
            "element {i} of {n}"
        );
        assert_eq!((***a)[i], i as u32);
    }
    // Writes through the slice are writes to the storage.
    for x in a.iter_mut() {
        *x += 1000;
    }
    a.reverse();
    for i in 0..n {
        assert_eq!(*(***a).get(i).unwrap(), (n - 1 - i) as u32 + 1000);
    }
}

/// A view of any length has the auto traits of its elements.
#[allow(dead_code)]
fn views_have_the_auto_traits_of_their_elements<D: Nat, T>()
where
    T: Send + Sync + Unpin + std::panic::UnwindSafe + std::panic::RefUnwindSafe,
{
    fn auto<
        X: ?Sized + Send + Sync + Unpin + std::panic::UnwindSafe + std::panic::RefUnwindSafe,
    >() {
    }
    auto::<View<D, T>>();
    auto::<&View<D, T>>();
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
    let n = entype!({ 5 });
    let m = entype!({ 3 });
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
    assert_eq!(&(**a)[1..3], [1, 4]);
    a.sort();
    assert_eq!(*a, [1, 1, 3, 4, 5]);
    a[U0] = 9;
    // `first` is the array's own, proven by `U5`: no `Option`.
    assert_eq!(*a.first(), 9);
    assert_eq!((**a).first(), Some(&9));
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
            let boxed: Box<Array<$n, u32>> =
                range(Z, <$n>::default()).map(|i| i as u32 * 3).collect();
            let collected: Array<$n, u32> =
                range(Z, <$n>::default()).map(|i| i as u32 * 3).collect();
            assert_eq!(*boxed, collected);
        )*};
    }
    // Every digit at each place, as for the slice view.
    each!(U0, U1, U7, U8, U9, U15, U63, U64, entype::nat::Static!(513));

    // A run-time length: a label, and the `Poly` a sum gives.
    {
        let n = entype!({ 5 });
        let m = entype!({ 3 });
        let one: Box<Array<_, usize>> = range(Z, n).map(|i| i * 2).collect();
        assert_eq!(**one, [0, 2, 4, 6, 8]);
        let sum: Box<Array<_, usize>> = range(Z, n.nat_add(m)).map(|i| i).collect();
        assert_eq!(sum.len(), 8);
        assert_eq!((***sum)[7], 7);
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
    let result = catch_unwind(AssertUnwindSafe(|| -> Box<Array<U9, Counted>> {
        range(Z, <U9>::default())
            .map(|i| {
                assert!(i < 5, "the sixth element fails");
                Counted(drops.clone())
            })
            .collect()
    }));
    assert!(result.is_err());
    // The five built before the panic are dropped, once each.
    assert_eq!(drops.get(), 5);

    // A finished array drops each element once.
    drops.set(0);
    let finished: Box<Array<U9, Counted>> = range(Z, <U9>::default())
        .map(|_| Counted(drops.clone()))
        .collect();
    drop(finished);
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
            let a: Box<Array<N, u64>> = range(Z, N::default()).map(|i| i as u64).collect();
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
        let n = entype!({ 5 });
        let m = entype!({ 3 });
        let a: Array<_, usize> = range(Z, n).map(|i| i).collect();
        // A run-time array is only its boxed slice: `dim` reads the number
        // back off the slice's length.
        assert_eq!(size_of_val(&a), size_of::<Box<[usize]>>());
        let n2 = a.dim();
        same_type(n2, n);
        assert_eq!(n2.value(), 5);
        // A `Poly` length reads back too, through every way of building.
        let b: Box<Array<_, usize>> = range(Z, n.nat_add(m)).map(|i| i).collect();
        assert_eq!(b.dim().value(), 8);
        let c = a.append(*b);
        assert_eq!(c.dim().value(), 13);
        let (rest, last) = c.push(99).pop();
        assert_eq!((rest.dim().value(), last), (13, 99));
    };
}

#[test]
#[entype]
fn views_borrow_the_elements_with_the_length_in_their_type() {
    let mut a: Array<U5, usize> = range(Z, U5).collect();
    {
        let r: &mut View<U5, usize> = &mut a;
        same_type(r.dim(), U5::default());
        r[U0] = 10;
        // `split_at_mut` gives two mutable views that do not overlap.
        let (head, tail) = r.split_at_mut(U2);
        head[U1] += 100;
        tail[U2] += 1000;
        same_type((head.dim(), tail.dim()), (U2::default(), U3::default()));
        // `get` and `[]` take a part, with its length by type.
        let middle = r.get_mut(span(U1, U4));
        same_type(middle.dim(), U3::default());
        middle[U0] += 1;
        r[..=U0][U0] += 1;
        // It iterates for the whole borrow.
        for x in r.fixed_iter_mut().into_iter() {
            *x += 1;
        }
    }
    assert_eq!(*a, [12, 103, 3, 4, 1005]);

    // Parts by `[]`, of the array itself.
    let (front, back) = (&a[..U2], &a[U2..]);
    same_type((front.dim(), back.dim()), (U2::default(), U3::default()));
    assert_eq!((front[U1], back[U0], a[U4]), (103, 3, 1005));
    assert_eq!(a[span(U1, U3)], [103, 3]);
    // A view iterates as a slice does.
    let r: &View<U5, usize> = &a;
    let mut by_ref = 0;
    for x in r {
        by_ref += x;
    }
    assert_eq!(by_ref, r.into_iter().sum::<usize>());
    // `first` and `last` need no check: the types prove the view is not
    // empty.
    assert_eq!((*r.first(), *r.last(), *back.first()), (12, 1005, 3));

    let mut c: Array<U3, i32> = [1, 2, 3].into();
    {
        let m: &mut View<U3, i32> = &mut c;
        *m.first_mut() += 10;
        *m.last_mut() += 30;
        assert_eq!((*m.first(), *m.last()), (11, 33));
    }
    assert_eq!(*c, [11, 2, 33]);

    // A static length is not stored: a view of it is one pointer. A labeled
    // one is a pointer and the length.
    assert_eq!(
        core::mem::size_of::<&View<U5, u64>>(),
        core::mem::size_of::<*const u64>()
    );
    assert_eq!(
        core::mem::size_of::<&mut View<U5, u64>>(),
        core::mem::size_of::<*mut u64>()
    );

    // A labeled length splits too, as `Array::into_split_at` does.
    let m = entype!({ 2 });
    let n = entype!({ 3 });
    let mut b: Array<_, i32> = range(Z, m + n).map(|i| i as i32).collect();
    fn size_of_ref<V: ?Sized>(_: &V) -> usize {
        core::mem::size_of::<&V>()
    }
    assert_eq!(
        size_of_ref::<View<_, i32>>(&b),
        core::mem::size_of::<&[i32]>()
    );
    let (head, tail) = b.split_at(m);
    same_type((head.dim(), tail.dim()), (m, n));
    let doubled: Array<_, i32> = tail.fixed_iter().map(|x| x * 2).collect();
    assert_eq!(*doubled, [4, 6, 8]);
    same_type(b[m..].dim(), n);
    for x in &mut *b {
        *x = -*x;
    }
    assert_eq!(*b, [0, -1, -2, -3, -4]);
    assert_eq!(format!("{:?}", &b[..]), "[0, -1, -2, -3, -4]");
}

/// Whether a reference to `V` is a plain pointer, one word.
fn is_thin<V: ?Sized>(_: &V) -> bool {
    size_of::<&V>() == size_of::<*const ()>()
}

/// Whether a reference to `V` is a fat pointer: a pointer and a length, as
/// `&[T]` is.
fn is_fat<V: ?Sized>(_: &V) -> bool {
    size_of::<&V>() == size_of::<*const [()]>()
}

/// A reference to a view of a static length is a plain pointer: the length is
/// in the type. One to a view of a labeled length is a fat pointer, whose
/// length is the value of the label.
#[test]
#[entype]
fn a_view_reference_is_thin_for_a_static_length_and_fat_for_a_labeled_one() {
    // Static lengths, also made by arithmetic, and through `Deref` and `get`.
    let mut a: Array<U8, u64> = range(Z, U8).map(|i| i as u64).collect();
    let view: &View<U8, u64> = &a;
    assert!(is_thin(view));
    assert_eq!(
        view as *const View<U8, u64> as *const u64,
        a.as_slice().as_ptr()
    );
    assert!(is_thin(a.get(U2..)));
    assert!(is_thin(a.get_mut(..U3)));
    let none: Array<U0, ()> = [].into();
    assert!(is_thin(&*none));
    type Thousand = Array<Static!(1000), u8>;
    let big: Box<Thousand> = range(Z, <Static!(1000)>::default()).map(|_| 0).collect();
    assert!(is_thin(&**big));
    let sum: Array<Sum<U3, U4>, [u8; 3]> = range(Z, U7).map(|_| [0; 3]).collect();
    assert!(is_thin(&*sum));
    // In code generic over a static length too.
    fn generic<D: Static>(view: &View<D, u64>) -> bool {
        is_thin(view)
    }
    assert!(generic(&a));

    // Labeled lengths, alone or in arithmetic. The pointer holds the length.
    let n = entype!({ 3 });
    let m = entype!({ 2 });
    let b: Array<_, u64> = range(Z, n).map(|i| i as u64).collect();
    let c: Array<_, u64> = range(Z, n + m).map(|i| i as u64).collect();
    let d: Array<_, u64> = range(Z, n * m).map(|i| i as u64).collect();
    let e: Array<_, u64> = range(Z, n + U1).map(|i| i as u64).collect();
    macro_rules! fat_with_length {
        ($view:expr, $len:expr) => {{
            let view = $view;
            assert!(is_fat(view));
            assert_eq!((view as *const _ as *const [u64]).len(), $len);
        }};
    }
    fat_with_length!(&*b, 3);
    fat_with_length!(&*c, 5);
    fat_with_length!(&*d, 6);
    fat_with_length!(&*e, 4);
    fat_with_length!(c.get(..n), 3);
    // A part of a static length, of a labeled array, is a plain pointer.
    assert!(is_thin(e.get(..U1)));
}

#[test]
fn split_at_on_a_borrowed_array_borrows_the_parts() {
    let a: Array<U5, String> = range(Z, U5).map(|i| i.to_string()).collect();
    let r = &a;
    let (head, tail) = r.split_at(U2);
    same_type(head.dim(), U2);
    assert_eq!(tail.as_slice()[0], "2");
}

#[test]
#[entype]
fn a_view_iterates_from_both_ends() {
    let a: Array<U5, u32> = [1, 2, 3, 4, 5].into();
    let mut it = (&a).into_iter();
    assert_eq!(it.len(), 5);
    assert_eq!((it.next(), it.next_back()), (Some(&1), Some(&5)));
    assert_eq!(it.len(), 3);
    assert_eq!(it.clone().collect::<Vec<_>>(), [&2, &3, &4]);
    assert_eq!(
        (it.next_back(), it.next(), it.next()),
        (Some(&4), Some(&2), Some(&3))
    );
    assert_eq!((it.next(), it.next_back(), it.len()), (None, None, 0));

    // A run-time length, through `&mut` and back.
    let n = entype!({ 4 });
    let mut b: Array<_, u32> = range(Z, n).map(|i| i as u32).collect();
    for x in &mut b {
        *x *= 10;
    }
    let back: Vec<u32> = (&b).into_iter().rev().copied().collect();
    assert_eq!(back, [30, 20, 10, 0]);

    let none: Array<U0, u32> = [].into();
    assert_eq!((&none).into_iter().next(), None);

    // Behind `dyn Iterator`.
    let erased: &mut dyn Iterator<Item = &u32> = &mut (&a).into_iter();
    assert_eq!(erased.sum::<u32>(), 15);
}

/// Counts drops, to check what `IntoIter` drops.
struct Drops<'a>(&'a core::cell::Cell<usize>);

impl Drop for Drops<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
#[entype]
#[allow(unsafe_code)]
fn into_iter_drops_each_element_once() {
    use entype::iter::DoubleEndedFixedIterator;

    let dropped = core::cell::Cell::new(0);
    // Static, then labeled: storage inline, then in a box.
    let a: Array<U5, Drops<'_>> = range(Z, U5).map(|_| Drops(&dropped)).collect();
    let mut it = a.into_fixed_iter();
    // SAFETY: two calls from the front and one from the back, for a count of
    // five, on an iterator not passed on.
    unsafe {
        drop(it.next_unchecked());
        drop(it.next_back_unchecked());
        drop(it.next_unchecked());
    }
    assert_eq!(dropped.get(), 3);
    drop(it);
    assert_eq!(dropped.get(), 5);

    let n = entype!({ 4 });
    let b: Array<_, Drops<'_>> = range(Z, n).map(|_| Drops(&dropped)).collect();
    let mut it = b.into_fixed_iter();
    // SAFETY: one call, for a count of four.
    unsafe { drop(it.next_back_unchecked()) };
    drop(it);
    assert_eq!(dropped.get(), 9);

    // Moved all out through a `for` loop, nothing is dropped twice.
    let c: Array<_, Drops<'_>> = range(Z, n).map(|_| Drops(&dropped)).collect();
    for x in c.into_fixed_iter() {
        drop(x);
    }
    assert_eq!(dropped.get(), 13);

    // Zero-sized elements move out too.
    let units: Array<U3, ()> = [(), (), ()].into();
    assert_eq!(units.into_fixed_iter().into_iter().count(), 3);
}

#[test]
fn into_iter_moves_after_a_boxed_element_is_dropped() {
    let dropped = core::cell::Cell::new(0);
    // A static length: the storage moves with the iterator, slots of boxes
    // already dropped too.
    let a: Array<U4, Box<Drops<'_>>> = range(Z, U4).map(|_| Box::new(Drops(&dropped))).collect();
    let mut it = a.into_iter();
    drop(it.next());
    drop(it.next_back());
    let mut it = Box::new(std::hint::black_box(it));
    drop(it.next());
    assert_eq!(dropped.get(), 3);
    let rest: Vec<_> = (*it).collect();
    assert_eq!((rest.len(), dropped.get()), (1, 3));
    drop(rest);
    assert_eq!(dropped.get(), 4);

    // Moved, then dropped with elements left.
    let b: Array<U3, Box<Drops<'_>>> = range(Z, U3).map(|_| Box::new(Drops(&dropped))).collect();
    let mut it = b.into_iter();
    drop(it.next());
    drop(std::hint::black_box(it));
    assert_eq!(dropped.get(), 7);
}

/// Counts drops as `Drops` does, and then panics if it holds `true`.
struct PanicsOnDrop<'a>(&'a core::cell::Cell<usize>, bool);

impl Drop for PanicsOnDrop<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
        assert!(!self.1, "a drop that panics");
    }
}

#[test]
#[entype]
fn into_iter_frees_its_box_when_a_drop_panics() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let dropped = core::cell::Cell::new(0);
    let n = entype!({ 4 });
    let a: Array<_, PanicsOnDrop<'_>> = range(Z, n)
        .map(|i| PanicsOnDrop(&dropped, i == 2))
        .collect();
    let mut it = a.into_iter();
    drop(it.next());
    let result = catch_unwind(AssertUnwindSafe(move || drop(it)));
    assert!(result.is_err());
    // Each element is dropped once, the one after the panic too. Under Miri,
    // a box not freed would show as a leak.
    assert_eq!(dropped.get(), 4);
}

#[test]
#[entype]
fn into_std_gives_a_rust_array_or_the_boxed_slice() {
    // A static length: the Rust array, as it is.
    let a: Array<U3, u32> = [1, 2, 3].into();
    assert_eq!(a.into_std(), Ok([1, 2, 3]));
    let words: Array<U2, String> = [String::from("a"), String::from("b")].into();
    assert_eq!(words.into_std(), Ok([String::from("a"), String::from("b")]));

    // Each element is moved, not dropped, and then dropped once.
    let dropped = core::cell::Cell::new(0);
    let c: Array<U3, Drops<'_>> = range(Z, U3).map(|_| Drops(&dropped)).collect();
    let moved = c.into_std::<3>();
    assert_eq!(dropped.get(), 0);
    drop(moved);
    assert_eq!(dropped.get(), 3);

    // A labeled length: the boxed slice it holds, even when it is `N` long.
    let n = entype!({ 3 });
    let b: Array<_, u32> = range(Z, n).map(|i| i as u32).collect();
    assert_eq!(b.into_std::<3>(), Err(Box::from([0, 1, 2])));
}

#[test]
#[entype]
fn as_std_borrows_a_rust_array_or_the_slice() {
    let mut a: Array<U4, u32> = [1, 2, 3, 4].into();
    assert_eq!(a.as_std(), Ok(&[1, 2, 3, 4]));
    a.as_std_mut::<4>().expect("a static length")[0] = 9;
    assert_eq!(a.get(U1..).as_std(), Ok(&[2, 3, 4]));
    assert_eq!(*a, [9, 2, 3, 4]);

    let n = entype!({ 2 });
    let mut b: Array<_, u32> = range(Z, n).map(|i| i as u32).collect();
    assert_eq!(b.as_std::<2>(), Err(&[0, 1][..]));
    b.as_std_mut::<2>().expect_err("a labeled length")[1] = 7;
    assert_eq!(*b, [0, 7]);
}

#[test]
#[entype]
fn swap_takes_two_indices_proven_in_bounds() {
    use entype::proof::UsizeBounds;

    let mut a: Array<U4, u32> = [1, 2, 3, 4].into();
    a.swap(U0, U3);
    assert_eq!(*a, [4, 2, 3, 1]);
    a.swap(U1, U1);
    assert_eq!(*a, [4, 2, 3, 1]);
    a.get_mut(U1..).swap(U0, U2);
    assert_eq!(*a, [4, 1, 3, 2]);

    // A run-time length, with indices checked on purpose.
    let n = entype!({ 3 });
    let mut b: Array<_, String> = range(Z, n).map(|i| i.to_string()).collect();
    let (i, j) = (0.below(n).expect("0 < 3"), 2.below(n).expect("2 < 3"));
    b.swap(i, j);
    assert_eq!(*b, ["2", "1", "0"]);
}
