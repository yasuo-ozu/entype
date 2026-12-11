//! Exhaustive check of the type-level arithmetic.
//!
//! Each line asserts a *type identity*, not just an equal value: because the
//! numerals are canonical, `Sum<U3, U4>` must resolve to literally `U7`. A
//! carry bug or a stray leading zero fails to compile rather than failing at
//! runtime.
#![allow(clippy::let_unit_value)]

use entype::algebra::*;
#[cfg(feature = "alloc")]
use entype::array::*;
use entype::nat::*;

/// Compiles only when both arguments have the same type.
fn same_type<T>(_: T, _: T) {}

/// Sums that reach `StaticAddCarry`, across every digit pair.
///
/// The grid below spans `U0..=U8`, where a carry never escapes the
/// `impl<M: StaticInc> StaticAddCarry<M> for Z` base case — so the table's
/// digit-pair entries went unreached by the whole suite. Reaching one needs
/// both operands at two or more octal digits *and* a low-digit sum of eight or
/// more; reaching them *all* needs the low-digit pair varied rather than the
/// magnitude, which is why these are `8+j` plus `8+k` over the full square
/// rather than a handful of round numbers. `Static!` writes the sums.
#[cfg(feature = "macros")]
#[test]
fn addition_carries_across_every_digit_pair() {
    same_type(<Sum<U8, U8>>::default(), <Static!(16)>::default());
    same_type(<Sum<U8, U9>>::default(), <Static!(17)>::default());
    same_type(<Sum<U8, U10>>::default(), <Static!(18)>::default());
    same_type(<Sum<U8, U11>>::default(), <Static!(19)>::default());
    same_type(<Sum<U8, U12>>::default(), <Static!(20)>::default());
    same_type(<Sum<U8, U13>>::default(), <Static!(21)>::default());
    same_type(<Sum<U8, U14>>::default(), <Static!(22)>::default());
    same_type(<Sum<U8, U15>>::default(), <Static!(23)>::default());
    same_type(<Sum<U9, U8>>::default(), <Static!(17)>::default());
    same_type(<Sum<U9, U9>>::default(), <Static!(18)>::default());
    same_type(<Sum<U9, U10>>::default(), <Static!(19)>::default());
    same_type(<Sum<U9, U11>>::default(), <Static!(20)>::default());
    same_type(<Sum<U9, U12>>::default(), <Static!(21)>::default());
    same_type(<Sum<U9, U13>>::default(), <Static!(22)>::default());
    same_type(<Sum<U9, U14>>::default(), <Static!(23)>::default());
    same_type(<Sum<U9, U15>>::default(), <Static!(24)>::default());
    same_type(<Sum<U10, U8>>::default(), <Static!(18)>::default());
    same_type(<Sum<U10, U9>>::default(), <Static!(19)>::default());
    same_type(<Sum<U10, U10>>::default(), <Static!(20)>::default());
    same_type(<Sum<U10, U11>>::default(), <Static!(21)>::default());
    same_type(<Sum<U10, U12>>::default(), <Static!(22)>::default());
    same_type(<Sum<U10, U13>>::default(), <Static!(23)>::default());
    same_type(<Sum<U10, U14>>::default(), <Static!(24)>::default());
    same_type(<Sum<U10, U15>>::default(), <Static!(25)>::default());
    same_type(<Sum<U11, U8>>::default(), <Static!(19)>::default());
    same_type(<Sum<U11, U9>>::default(), <Static!(20)>::default());
    same_type(<Sum<U11, U10>>::default(), <Static!(21)>::default());
    same_type(<Sum<U11, U11>>::default(), <Static!(22)>::default());
    same_type(<Sum<U11, U12>>::default(), <Static!(23)>::default());
    same_type(<Sum<U11, U13>>::default(), <Static!(24)>::default());
    same_type(<Sum<U11, U14>>::default(), <Static!(25)>::default());
    same_type(<Sum<U11, U15>>::default(), <Static!(26)>::default());
    same_type(<Sum<U12, U8>>::default(), <Static!(20)>::default());
    same_type(<Sum<U12, U9>>::default(), <Static!(21)>::default());
    same_type(<Sum<U12, U10>>::default(), <Static!(22)>::default());
    same_type(<Sum<U12, U11>>::default(), <Static!(23)>::default());
    same_type(<Sum<U12, U12>>::default(), <Static!(24)>::default());
    same_type(<Sum<U12, U13>>::default(), <Static!(25)>::default());
    same_type(<Sum<U12, U14>>::default(), <Static!(26)>::default());
    same_type(<Sum<U12, U15>>::default(), <Static!(27)>::default());
    same_type(<Sum<U13, U8>>::default(), <Static!(21)>::default());
    same_type(<Sum<U13, U9>>::default(), <Static!(22)>::default());
    same_type(<Sum<U13, U10>>::default(), <Static!(23)>::default());
    same_type(<Sum<U13, U11>>::default(), <Static!(24)>::default());
    same_type(<Sum<U13, U12>>::default(), <Static!(25)>::default());
    same_type(<Sum<U13, U13>>::default(), <Static!(26)>::default());
    same_type(<Sum<U13, U14>>::default(), <Static!(27)>::default());
    same_type(<Sum<U13, U15>>::default(), <Static!(28)>::default());
    same_type(<Sum<U14, U8>>::default(), <Static!(22)>::default());
    same_type(<Sum<U14, U9>>::default(), <Static!(23)>::default());
    same_type(<Sum<U14, U10>>::default(), <Static!(24)>::default());
    same_type(<Sum<U14, U11>>::default(), <Static!(25)>::default());
    same_type(<Sum<U14, U12>>::default(), <Static!(26)>::default());
    same_type(<Sum<U14, U13>>::default(), <Static!(27)>::default());
    same_type(<Sum<U14, U14>>::default(), <Static!(28)>::default());
    same_type(<Sum<U14, U15>>::default(), <Static!(29)>::default());
    same_type(<Sum<U15, U8>>::default(), <Static!(23)>::default());
    same_type(<Sum<U15, U9>>::default(), <Static!(24)>::default());
    same_type(<Sum<U15, U10>>::default(), <Static!(25)>::default());
    same_type(<Sum<U15, U11>>::default(), <Static!(26)>::default());
    same_type(<Sum<U15, U12>>::default(), <Static!(27)>::default());
    same_type(<Sum<U15, U13>>::default(), <Static!(28)>::default());
    same_type(<Sum<U15, U14>>::default(), <Static!(29)>::default());
    same_type(<Sum<U15, U15>>::default(), <Static!(30)>::default());

    // And the values agree, so a canonical-but-wrong numeral is caught too.
    assert_eq!(<Sum<U15, U15> as Static>::USIZE, 30);
    assert_eq!(<Sum<U8, U15> as Static>::USIZE, 23);
}

#[test]
fn addition_grid() {
    same_type(<Sum<U0, U0>>::default(), U0::default());
    same_type(<Sum<U0, U1>>::default(), U1::default());
    same_type(<Sum<U0, U2>>::default(), U2::default());
    same_type(<Sum<U0, U3>>::default(), U3::default());
    same_type(<Sum<U0, U4>>::default(), U4::default());
    same_type(<Sum<U0, U5>>::default(), U5::default());
    same_type(<Sum<U0, U6>>::default(), U6::default());
    same_type(<Sum<U0, U7>>::default(), U7::default());
    same_type(<Sum<U0, U8>>::default(), U8::default());
    same_type(<Sum<U1, U0>>::default(), U1::default());
    same_type(<Sum<U1, U1>>::default(), U2::default());
    same_type(<Sum<U1, U2>>::default(), U3::default());
    same_type(<Sum<U1, U3>>::default(), U4::default());
    same_type(<Sum<U1, U4>>::default(), U5::default());
    same_type(<Sum<U1, U5>>::default(), U6::default());
    same_type(<Sum<U1, U6>>::default(), U7::default());
    same_type(<Sum<U1, U7>>::default(), U8::default());
    same_type(<Sum<U1, U8>>::default(), U9::default());
    same_type(<Sum<U2, U0>>::default(), U2::default());
    same_type(<Sum<U2, U1>>::default(), U3::default());
    same_type(<Sum<U2, U2>>::default(), U4::default());
    same_type(<Sum<U2, U3>>::default(), U5::default());
    same_type(<Sum<U2, U4>>::default(), U6::default());
    same_type(<Sum<U2, U5>>::default(), U7::default());
    same_type(<Sum<U2, U6>>::default(), U8::default());
    same_type(<Sum<U2, U7>>::default(), U9::default());
    same_type(<Sum<U2, U8>>::default(), U10::default());
    same_type(<Sum<U3, U0>>::default(), U3::default());
    same_type(<Sum<U3, U1>>::default(), U4::default());
    same_type(<Sum<U3, U2>>::default(), U5::default());
    same_type(<Sum<U3, U3>>::default(), U6::default());
    same_type(<Sum<U3, U4>>::default(), U7::default());
    same_type(<Sum<U3, U5>>::default(), U8::default());
    same_type(<Sum<U3, U6>>::default(), U9::default());
    same_type(<Sum<U3, U7>>::default(), U10::default());
    same_type(<Sum<U3, U8>>::default(), U11::default());
    same_type(<Sum<U4, U0>>::default(), U4::default());
    same_type(<Sum<U4, U1>>::default(), U5::default());
    same_type(<Sum<U4, U2>>::default(), U6::default());
    same_type(<Sum<U4, U3>>::default(), U7::default());
    same_type(<Sum<U4, U4>>::default(), U8::default());
    same_type(<Sum<U4, U5>>::default(), U9::default());
    same_type(<Sum<U4, U6>>::default(), U10::default());
    same_type(<Sum<U4, U7>>::default(), U11::default());
    same_type(<Sum<U4, U8>>::default(), U12::default());
    same_type(<Sum<U5, U0>>::default(), U5::default());
    same_type(<Sum<U5, U1>>::default(), U6::default());
    same_type(<Sum<U5, U2>>::default(), U7::default());
    same_type(<Sum<U5, U3>>::default(), U8::default());
    same_type(<Sum<U5, U4>>::default(), U9::default());
    same_type(<Sum<U5, U5>>::default(), U10::default());
    same_type(<Sum<U5, U6>>::default(), U11::default());
    same_type(<Sum<U5, U7>>::default(), U12::default());
    same_type(<Sum<U5, U8>>::default(), U13::default());
    same_type(<Sum<U6, U0>>::default(), U6::default());
    same_type(<Sum<U6, U1>>::default(), U7::default());
    same_type(<Sum<U6, U2>>::default(), U8::default());
    same_type(<Sum<U6, U3>>::default(), U9::default());
    same_type(<Sum<U6, U4>>::default(), U10::default());
    same_type(<Sum<U6, U5>>::default(), U11::default());
    same_type(<Sum<U6, U6>>::default(), U12::default());
    same_type(<Sum<U6, U7>>::default(), U13::default());
    same_type(<Sum<U6, U8>>::default(), U14::default());
    same_type(<Sum<U7, U0>>::default(), U7::default());
    same_type(<Sum<U7, U1>>::default(), U8::default());
    same_type(<Sum<U7, U2>>::default(), U9::default());
    same_type(<Sum<U7, U3>>::default(), U10::default());
    same_type(<Sum<U7, U4>>::default(), U11::default());
    same_type(<Sum<U7, U5>>::default(), U12::default());
    same_type(<Sum<U7, U6>>::default(), U13::default());
    same_type(<Sum<U7, U7>>::default(), U14::default());
    same_type(<Sum<U7, U8>>::default(), U15::default());
    same_type(<Sum<U8, U0>>::default(), U8::default());
    same_type(<Sum<U8, U1>>::default(), U9::default());
    same_type(<Sum<U8, U2>>::default(), U10::default());
    same_type(<Sum<U8, U3>>::default(), U11::default());
    same_type(<Sum<U8, U4>>::default(), U12::default());
    same_type(<Sum<U8, U5>>::default(), U13::default());
    same_type(<Sum<U8, U6>>::default(), U14::default());
    same_type(<Sum<U8, U7>>::default(), U15::default());
    same_type(<Sum<U8, U8>>::default(), U16::default());
}

#[test]
fn multiplication_grid() {
    same_type(<Prod<U0, U0>>::default(), U0::default());
    same_type(<Prod<U0, U1>>::default(), U0::default());
    same_type(<Prod<U0, U2>>::default(), U0::default());
    same_type(<Prod<U0, U3>>::default(), U0::default());
    same_type(<Prod<U0, U4>>::default(), U0::default());
    same_type(<Prod<U0, U5>>::default(), U0::default());
    same_type(<Prod<U0, U6>>::default(), U0::default());
    same_type(<Prod<U0, U7>>::default(), U0::default());
    same_type(<Prod<U1, U0>>::default(), U0::default());
    same_type(<Prod<U1, U1>>::default(), U1::default());
    same_type(<Prod<U1, U2>>::default(), U2::default());
    same_type(<Prod<U1, U3>>::default(), U3::default());
    same_type(<Prod<U1, U4>>::default(), U4::default());
    same_type(<Prod<U1, U5>>::default(), U5::default());
    same_type(<Prod<U1, U6>>::default(), U6::default());
    same_type(<Prod<U1, U7>>::default(), U7::default());
    same_type(<Prod<U2, U0>>::default(), U0::default());
    same_type(<Prod<U2, U1>>::default(), U2::default());
    same_type(<Prod<U2, U2>>::default(), U4::default());
    same_type(<Prod<U2, U3>>::default(), U6::default());
    same_type(<Prod<U2, U4>>::default(), U8::default());
    same_type(<Prod<U2, U5>>::default(), U10::default());
    same_type(<Prod<U2, U6>>::default(), U12::default());
    same_type(<Prod<U2, U7>>::default(), U14::default());
    same_type(<Prod<U3, U0>>::default(), U0::default());
    same_type(<Prod<U3, U1>>::default(), U3::default());
    same_type(<Prod<U3, U2>>::default(), U6::default());
    same_type(<Prod<U3, U3>>::default(), U9::default());
    same_type(<Prod<U3, U4>>::default(), U12::default());
    same_type(<Prod<U3, U5>>::default(), U15::default());
    same_type(<Prod<U3, U6>>::default(), U18::default());
    same_type(<Prod<U3, U7>>::default(), U21::default());
    same_type(<Prod<U4, U0>>::default(), U0::default());
    same_type(<Prod<U4, U1>>::default(), U4::default());
    same_type(<Prod<U4, U2>>::default(), U8::default());
    same_type(<Prod<U4, U3>>::default(), U12::default());
    same_type(<Prod<U4, U4>>::default(), U16::default());
    same_type(<Prod<U4, U5>>::default(), U20::default());
    same_type(<Prod<U4, U6>>::default(), U24::default());
    same_type(<Prod<U4, U7>>::default(), U28::default());
    same_type(<Prod<U5, U0>>::default(), U0::default());
    same_type(<Prod<U5, U1>>::default(), U5::default());
    same_type(<Prod<U5, U2>>::default(), U10::default());
    same_type(<Prod<U5, U3>>::default(), U15::default());
    same_type(<Prod<U5, U4>>::default(), U20::default());
    same_type(<Prod<U5, U5>>::default(), U25::default());
    same_type(<Prod<U5, U6>>::default(), U30::default());
    same_type(<Prod<U5, U7>>::default(), U35::default());
    same_type(<Prod<U6, U0>>::default(), U0::default());
    same_type(<Prod<U6, U1>>::default(), U6::default());
    same_type(<Prod<U6, U2>>::default(), U12::default());
    same_type(<Prod<U6, U3>>::default(), U18::default());
    same_type(<Prod<U6, U4>>::default(), U24::default());
    same_type(<Prod<U6, U5>>::default(), U30::default());
    same_type(<Prod<U6, U6>>::default(), U36::default());
    same_type(<Prod<U6, U7>>::default(), U42::default());
    same_type(<Prod<U7, U0>>::default(), U0::default());
    same_type(<Prod<U7, U1>>::default(), U7::default());
    same_type(<Prod<U7, U2>>::default(), U14::default());
    same_type(<Prod<U7, U3>>::default(), U21::default());
    same_type(<Prod<U7, U4>>::default(), U28::default());
    same_type(<Prod<U7, U5>>::default(), U35::default());
    same_type(<Prod<U7, U6>>::default(), U42::default());
    same_type(<Prod<U7, U7>>::default(), U49::default());
}

#[test]
fn increment_chains() {
    same_type(<Inc<U0>>::default(), U1::default());
    same_type(<Inc<U1>>::default(), U2::default());
    same_type(<Inc<U2>>::default(), U3::default());
    same_type(<Inc<U3>>::default(), U4::default());
    same_type(<Inc<U4>>::default(), U5::default());
    same_type(<Inc<U5>>::default(), U6::default());
    same_type(<Inc<U6>>::default(), U7::default());
    same_type(<Inc<U7>>::default(), U8::default());
    same_type(<Inc<U8>>::default(), U9::default());
    same_type(<Inc<U9>>::default(), U10::default());
    same_type(<Inc<U10>>::default(), U11::default());
    same_type(<Inc<U11>>::default(), U12::default());
    same_type(<Inc<U12>>::default(), U13::default());
    same_type(<Inc<U13>>::default(), U14::default());
    same_type(<Inc<U14>>::default(), U15::default());
    same_type(<Inc<U15>>::default(), U16::default());
}

/// `NatInc` over a static number, asserted the way the rest of this file
/// asserts: as a type identity, so a carry bug fails to compile rather than at
/// run time.
#[test]
fn nat_increment_of_a_static_number() {
    same_type(<Inc<U0>>::default(), U1::default());
    same_type(<Inc<U1>>::default(), U2::default());
    same_type(<Inc<U2>>::default(), U3::default());
    same_type(<Inc<U3>>::default(), U4::default());
    same_type(<Inc<U7>>::default(), U8::default());
    same_type(<Inc<U8>>::default(), U9::default());
    same_type(<Inc<U15>>::default(), U16::default());
    same_type(<Inc<U31>>::default(), U32::default());
    same_type(<Inc<U63>>::default(), U64::default());
}

/// The redundancy `NatInc`'s docs claim: incrementing and adding one are not
/// merely equal in value but the same type, which is what canonicity buys and
/// what lets a caller pick whichever reads better.
#[test]
fn incrementing_and_adding_one_are_the_same_type() {
    same_type(<Inc<U0>>::default(), <Sum<U0, U1>>::default());
    same_type(<Inc<U5>>::default(), <Sum<U5, U1>>::default());
    same_type(<Inc<U16>>::default(), <Sum<U16, U1>>::default());
    same_type(<Inc<U31>>::default(), <Sum<U31, U1>>::default());
}

#[test]
fn nat_increment_computes_the_value_for_a_static_number() {
    assert_eq!(U0::default().inc().value(), 1);
    assert_eq!(U7::default().inc().value(), 8);
    assert_eq!(U63::default().inc().value(), 64);
}

/// A dynamic number has no type to resolve, so the value is computed instead,
/// and the result is the polynomial `n + 1`, the same type `NatAdd` gives.
#[cfg(feature = "macros")]
#[test]
#[entype::entype]
fn nat_increment_of_a_dynamic_number_stays_dynamic() {
    let n = entype!(4);
    let zero = entype!(0);
    let incremented = n.inc();
    same_type(incremented, n.nat_add(U1::default()));
    assert_eq!(incremented.value(), 5);
    assert_eq!(zero.inc().value(), 1);
    fn statik<N: Nat>(_: N) -> Option<usize> {
        N::STATIC
    }
    assert_eq!(statik(n), None);
    assert_eq!(statik(incremented), None);
}

#[test]
fn values_agree_with_the_types() {
    assert_eq!(U0::USIZE, 0);
    assert_eq!(U1::USIZE, 1);
    assert_eq!(U2::USIZE, 2);
    assert_eq!(U3::USIZE, 3);
    assert_eq!(U5::USIZE, 5);
    assert_eq!(U7::USIZE, 7);
    assert_eq!(U8::USIZE, 8);
    assert_eq!(U15::USIZE, 15);
    assert_eq!(U16::USIZE, 16);
    assert_eq!(U31::USIZE, 31);
    assert_eq!(U32::USIZE, 32);
    assert_eq!(U63::USIZE, 63);
    assert_eq!(U64::USIZE, 64);
}

#[cfg(feature = "alloc")]
#[test]
fn storage_length_matches_the_number() {
    assert_eq!(<Repr<U0, bool> as StaticCells<bool>>::LEN, 0);
    assert_eq!(<Repr<U1, bool> as StaticCells<bool>>::LEN, 1);
    assert_eq!(<Repr<U2, bool> as StaticCells<bool>>::LEN, 2);
    assert_eq!(<Repr<U3, bool> as StaticCells<bool>>::LEN, 3);
    assert_eq!(<Repr<U4, bool> as StaticCells<bool>>::LEN, 4);
    assert_eq!(<Repr<U5, bool> as StaticCells<bool>>::LEN, 5);
    assert_eq!(<Repr<U7, bool> as StaticCells<bool>>::LEN, 7);
    assert_eq!(<Repr<U8, bool> as StaticCells<bool>>::LEN, 8);
    assert_eq!(<Repr<U9, bool> as StaticCells<bool>>::LEN, 9);
    assert_eq!(<Repr<U15, bool> as StaticCells<bool>>::LEN, 15);
    assert_eq!(<Repr<U16, bool> as StaticCells<bool>>::LEN, 16);
    assert_eq!(<Repr<U17, bool> as StaticCells<bool>>::LEN, 17);
    assert_eq!(<Repr<U31, bool> as StaticCells<bool>>::LEN, 31);
    assert_eq!(<Repr<U33, bool> as StaticCells<bool>>::LEN, 33);
    assert_eq!(<Repr<U64, bool> as StaticCells<bool>>::LEN, 64);
    // And through the arithmetic, which is where a wrong `Repr` would
    // silently truncate a tensor product.
    assert_eq!(<Repr<Sum<U9, U7>, bool> as StaticCells<bool>>::LEN, 16);
    assert_eq!(<Repr<Prod<U5, U5>, bool> as StaticCells<bool>>::LEN, 25);
}

#[test]
fn byte_counts_round_up() {
    same_type(<Bytes<U0>>::default(), U0::default());
    same_type(<Bytes<U1>>::default(), U1::default());
    same_type(<Bytes<U2>>::default(), U1::default());
    same_type(<Bytes<U3>>::default(), U1::default());
    same_type(<Bytes<U4>>::default(), U1::default());
    same_type(<Bytes<U5>>::default(), U1::default());
    same_type(<Bytes<U6>>::default(), U1::default());
    same_type(<Bytes<U7>>::default(), U1::default());
    same_type(<Bytes<U8>>::default(), U1::default());
    same_type(<Bytes<U9>>::default(), U2::default());
    same_type(<Bytes<U10>>::default(), U2::default());
    same_type(<Bytes<U11>>::default(), U2::default());
    same_type(<Bytes<U12>>::default(), U2::default());
    same_type(<Bytes<U13>>::default(), U2::default());
    same_type(<Bytes<U14>>::default(), U2::default());
    same_type(<Bytes<U15>>::default(), U2::default());
    same_type(<Bytes<U16>>::default(), U2::default());
    same_type(<Bytes<U17>>::default(), U3::default());
    same_type(<Bytes<U24>>::default(), U3::default());
    same_type(<Bytes<U31>>::default(), U4::default());
    same_type(<Bytes<U32>>::default(), U4::default());
    same_type(<Bytes<U33>>::default(), U5::default());
    same_type(<Bytes<U40>>::default(), U5::default());
    same_type(<Bytes<U48>>::default(), U6::default());
    same_type(<Bytes<U56>>::default(), U7::default());
    same_type(<Bytes<U63>>::default(), U8::default());
    same_type(<Bytes<U64>>::default(), U8::default());
}

/// Every number prints as its value and compares with a `usize`, also in
/// generic code where only `Nat` is known, through `*n`.
#[test]
fn numbers_print_and_compare_with_usize() {
    fn check<N: Nat>(n: N, value: usize) {
        assert!(*n == value);
        assert!(*n != value + 1);
        assert!(*n < value + 1);
        assert!(*n <= value);
        assert!(*n >= value);
        assert!(value == 0 || *n > value - 1);
        assert_eq!(*n, value);
        assert_eq!(n.pow(2), value * value); // a `usize` method, through `Deref`
        assert_eq!(format!("{n}"), value.to_string());
        assert_eq!(format!("{n:>5}"), format!("{value:>5}"));
        // `Nat` promises `Hash`.
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        std::hash::Hash::hash(&n, &mut hasher);
    }

    check(U0::default(), 0);
    check(U7::default(), 7);
    #[cfg(feature = "macros")]
    check(<Static!(100)>::default(), 100);

    #[cfg(feature = "macros")]
    {
        #[entype::entype]
        fn labeled() {
            let rows = entype!(2);
            let cols = entype!(3);
            check(rows, 2);
            check(rows.nat_add(cols), 5); // a `Poly`
            check(rows.nat_mul(cols).nat_add(U1::default()), 7);

            // A concrete number type also compares with itself.
            assert!(rows.nat_add(cols) == rows.nat_add(cols));
            assert!(rows.nat_add(cols) <= cols.nat_add(rows)); // one type, however written
            assert_eq!(rows, 2);
        }
        labeled();
    }
}

#[test]
fn a_static_number_debugs_as_its_name() {
    assert_eq!(format!("{:?}", U0::default()), "U0");
    assert_eq!(format!("{:?}", U3::default()), "U3");
    assert_eq!(format!("{:?}", U64::default()), "U64");
    // Past the aliases, still `U` and the value.
    assert_eq!(format!("{:?}", <Sum<U64, U36>>::default()), "U100");
}

/// Compiles only when `A` and `B` are one type. For numbers past `usize`,
/// which have no value to make.
#[cfg(feature = "macros")]
fn same_types<A: SameAs<B>, B>() {}
#[cfg(feature = "macros")]
trait SameAs<T> {}
#[cfg(feature = "macros")]
impl<T> SameAs<T> for T {}

/// `Static!` and `Nat!` give the types that the arithmetic gives, past 64
/// too. The proc macros work the integers out and write their digits.
#[cfg(feature = "macros")]
#[test]
fn macros_give_the_types_of_the_arithmetic() {
    // `Static!`, at the end of the names and above.
    let _: Static!(100) = U10 * U10;
    let _: D4<D4<D1<Z>>> = <Static!(100)>::default(); // 100 is 0o144
    same_type(<Static!(64)>::default(), U8 * U8);
    same_type(<Static!(65)>::default(), U64 + U1);
    same_type(<Static!(512)>::default(), U8 * U64);
    same_type(<Static!(1_000)>::default(), <Static!(100)>::default() * U10);
    same_type(<Static!(0x3e8)>::default(), <Static!(1000)>::default());
    same_type(
        <Static!(0o1750)>::default(),
        <Static!(0b1111101000)>::default(),
    );
    same_type(<Static!(1000u128)>::default(), <Static!(1000)>::default());
    // Past `u64`, up to `u128::MAX`: in the types only.
    same_types::<Static!(18446744073709551616), Prod<Static!(4294967296), Static!(4294967296)>>();
    same_types::<
        Static!(340282366920938463463374607431768211455),
        Diff<Prod<Static!(18446744073709551616), Static!(18446744073709551616)>, U1>,
    >();

    // `Nat!` of integers alone.
    same_type(<Nat!(2 * 3)>::default(), U6);
    same_type(<Nat!(1 + 2)>::default(), U3);
    same_type(<Nat!(1 + 2 * 3)>::default(), U7);
    same_type(<Nat!((1 + 2) * 3)>::default(), U9);
    same_type(<Nat!(10 - 3 - 5)>::default(), U2); // from left to right
    same_type(<Nat!(10 - (3 - 1))>::default(), U8);
    same_type(<Nat!(max(2, 3) * min(4, 5))>::default(), U12);
    same_type(<Nat!(max(7, 2 * 3) - min(1, 0))>::default(), U7);
    same_type(<Nat!(64 + 1)>::default(), <Static!(65)>::default());
    same_type(
        <Nat!(100 * 100 + 1)>::default(),
        <Static!(10001)>::default(),
    );
    same_types::<Nat!(4294967296 * 4294967296), Static!(18446744073709551616)>();

    // Through a `macro_rules!`, as fragments.
    macro_rules! twice_plus {
        ($n:literal, $t:ty) => {
            Nat!(2 * $n + $t)
        };
    }
    macro_rules! hundred_and {
        ($n:literal) => {
            Static!($n)
        };
    }
    same_type(<twice_plus!(3, U1)>::default(), U7);
    same_type(<hundred_and!(100)>::default(), U10 * U10);
    // An expression is one operand, as in parentheses.
    macro_rules! twice {
        ($e:expr) => {
            Nat!($e * 2)
        };
    }
    same_type(<twice!(1 + 2)>::default(), U6);
}
