//! Serde round trips, and the hostile inputs that must fail to deserialize.
#![cfg(all(feature = "serde", feature = "macros"))]

use core::fmt::Debug;

use entype::algebra::*;
use entype::array::*;
use entype::entype;
use entype::iter::{FixedIterator, range};

fn round_trip<T: PartialEq + Debug + serde::Serialize + for<'de> serde::Deserialize<'de>>(
    value: &T,
) {
    let json = serde_json::to_string(value).expect("serializes");
    let back: T = serde_json::from_str(&json).expect("deserializes");
    assert_eq!(value, &back, "round trip through {json:?}");
}

// -- Zero-sized markers: trivial, but exercised for every one of them, per
// -- the "do all of them or none" call in the README's "Serde support".

#[test]
fn markers_round_trip() {
    round_trip(&Z);
    round_trip(&U3::default());
    round_trip(&Empty::<i32>::default());
    round_trip(&Less);
    round_trip(&Equal);
    round_trip(&Greater);
}

// -- Data-carrying storage: `Halves`/`Snoc`/`Empty` recursively,
// -- `Vec`, a labeled number.

#[cfg(feature = "alloc")]
#[test]
fn static_storage_round_trips() {
    // Built through `StaticCells`: the trait that numbers build their storage
    // with is the crate's own.
    let zero: Repr<Z, i32> = StaticCells::from_fn_offset(0, &mut |i| i as i32);
    round_trip(&zero);

    let one: Repr<U1, i32> = StaticCells::from_fn_offset(0, &mut |i| i as i32);
    round_trip(&one);

    let two: Repr<U2, i32> = StaticCells::from_fn_offset(0, &mut |i| (i as i32) * 10);
    round_trip(&two);

    let five: Repr<U5, i32> = StaticCells::from_fn_offset(0, &mut |i| (i as i32) * 10);
    round_trip(&five);
}

/// A labeled number serializes as its value. It does not deserialize: the UI
/// cases check that.
#[cfg(feature = "alloc")]
#[test]
#[entype]
fn dyn_and_dyn_store_serialize() {
    let n = entype!(4);
    assert_eq!(serde_json::to_string(&n).expect("serializes"), "4");

    // A labeled number's storage is a `Box<[T]>` of its length.
    let store: Box<[i32]> = (0..*n).map(|i| (i as i32) * 10).collect();
    round_trip(&store);
}

// -- Array: a static round trip, a labeled one that only serializes, plus the
// -- negative case — a payload whose length does not match a static `D` must
// -- fail rather than build a length-mismatched `Array`.

#[cfg(feature = "alloc")]
#[test]
fn vect_static_round_trips() {
    let v: Array<_, _> = range(Z, <U4>::default()).map(|i| (i as i32) * 10).collect();
    round_trip(&v);
}

#[cfg(feature = "alloc")]
#[test]
#[entype]
fn vect_dyn_serializes_as_a_sequence() {
    let n = entype!(5);
    let v: Array<_, _> = range(Z, n).map(|i| (i as i32) * 10).collect();
    let json = serde_json::to_string(&v).expect("serializes");
    assert_eq!(json, "[0,10,20,30,40]");
}

#[cfg(feature = "alloc")]
#[test]
fn vect_rejects_wrong_length_payload() {
    // `Array<U3, i32>` needs exactly three elements; two must not
    // silently become a shorter `Array`, and four must not silently be
    // truncated.
    let too_short: Result<Array<U3, i32>, _> = serde_json::from_str("[1,2]");
    assert!(too_short.is_err(), "a short payload must not deserialize");

    let too_long: Result<Array<U3, i32>, _> = serde_json::from_str("[1,2,3,4]");
    assert!(too_long.is_err(), "a long payload must not deserialize");

    let just_right: Array<U3, i32> = serde_json::from_str("[1,2,3]").expect("length matches");
    assert_eq!(just_right.iter().copied().collect::<Vec<_>>(), [1, 2, 3]);
}
