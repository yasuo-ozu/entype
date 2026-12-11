//! Compile-time comparison.
//!
//! The orderings are checked as *type identities*, so a wrong comparison fails
//! to compile rather than at run time.

use entype::algebra::*;
use entype::nat::*;

fn same_type<T>(_: T, _: T) {}

/// Only callable when the type system can prove `I < N`.
fn needs_proof<N: Static, I>() -> usize
where
    I: Static + NatCmp<N>,
    <I as NatCmp<N>>::Out: IsLess,
{
    I::USIZE
}

#[test]
fn comparison_grid() {
    same_type(<Compare<U0, U0>>::default(), Equal);
    same_type(<Compare<U0, U1>>::default(), Less);
    same_type(<Compare<U0, U2>>::default(), Less);
    same_type(<Compare<U0, U3>>::default(), Less);
    same_type(<Compare<U0, U4>>::default(), Less);
    same_type(<Compare<U0, U5>>::default(), Less);
    same_type(<Compare<U0, U6>>::default(), Less);
    same_type(<Compare<U0, U7>>::default(), Less);
    same_type(<Compare<U0, U8>>::default(), Less);
    same_type(<Compare<U1, U0>>::default(), Greater);
    same_type(<Compare<U1, U1>>::default(), Equal);
    same_type(<Compare<U1, U2>>::default(), Less);
    same_type(<Compare<U1, U3>>::default(), Less);
    same_type(<Compare<U1, U4>>::default(), Less);
    same_type(<Compare<U1, U5>>::default(), Less);
    same_type(<Compare<U1, U6>>::default(), Less);
    same_type(<Compare<U1, U7>>::default(), Less);
    same_type(<Compare<U1, U8>>::default(), Less);
    same_type(<Compare<U2, U0>>::default(), Greater);
    same_type(<Compare<U2, U1>>::default(), Greater);
    same_type(<Compare<U2, U2>>::default(), Equal);
    same_type(<Compare<U2, U3>>::default(), Less);
    same_type(<Compare<U2, U4>>::default(), Less);
    same_type(<Compare<U2, U5>>::default(), Less);
    same_type(<Compare<U2, U6>>::default(), Less);
    same_type(<Compare<U2, U7>>::default(), Less);
    same_type(<Compare<U2, U8>>::default(), Less);
    same_type(<Compare<U3, U0>>::default(), Greater);
    same_type(<Compare<U3, U1>>::default(), Greater);
    same_type(<Compare<U3, U2>>::default(), Greater);
    same_type(<Compare<U3, U3>>::default(), Equal);
    same_type(<Compare<U3, U4>>::default(), Less);
    same_type(<Compare<U3, U5>>::default(), Less);
    same_type(<Compare<U3, U6>>::default(), Less);
    same_type(<Compare<U3, U7>>::default(), Less);
    same_type(<Compare<U3, U8>>::default(), Less);
    same_type(<Compare<U4, U0>>::default(), Greater);
    same_type(<Compare<U4, U1>>::default(), Greater);
    same_type(<Compare<U4, U2>>::default(), Greater);
    same_type(<Compare<U4, U3>>::default(), Greater);
    same_type(<Compare<U4, U4>>::default(), Equal);
    same_type(<Compare<U4, U5>>::default(), Less);
    same_type(<Compare<U4, U6>>::default(), Less);
    same_type(<Compare<U4, U7>>::default(), Less);
    same_type(<Compare<U4, U8>>::default(), Less);
    same_type(<Compare<U5, U0>>::default(), Greater);
    same_type(<Compare<U5, U1>>::default(), Greater);
    same_type(<Compare<U5, U2>>::default(), Greater);
    same_type(<Compare<U5, U3>>::default(), Greater);
    same_type(<Compare<U5, U4>>::default(), Greater);
    same_type(<Compare<U5, U5>>::default(), Equal);
    same_type(<Compare<U5, U6>>::default(), Less);
    same_type(<Compare<U5, U7>>::default(), Less);
    same_type(<Compare<U5, U8>>::default(), Less);
    same_type(<Compare<U6, U0>>::default(), Greater);
    same_type(<Compare<U6, U1>>::default(), Greater);
    same_type(<Compare<U6, U2>>::default(), Greater);
    same_type(<Compare<U6, U3>>::default(), Greater);
    same_type(<Compare<U6, U4>>::default(), Greater);
    same_type(<Compare<U6, U5>>::default(), Greater);
    same_type(<Compare<U6, U6>>::default(), Equal);
    same_type(<Compare<U6, U7>>::default(), Less);
    same_type(<Compare<U6, U8>>::default(), Less);
    same_type(<Compare<U7, U0>>::default(), Greater);
    same_type(<Compare<U7, U1>>::default(), Greater);
    same_type(<Compare<U7, U2>>::default(), Greater);
    same_type(<Compare<U7, U3>>::default(), Greater);
    same_type(<Compare<U7, U4>>::default(), Greater);
    same_type(<Compare<U7, U5>>::default(), Greater);
    same_type(<Compare<U7, U6>>::default(), Greater);
    same_type(<Compare<U7, U7>>::default(), Equal);
    same_type(<Compare<U7, U8>>::default(), Less);
    same_type(<Compare<U8, U0>>::default(), Greater);
    same_type(<Compare<U8, U1>>::default(), Greater);
    same_type(<Compare<U8, U2>>::default(), Greater);
    same_type(<Compare<U8, U3>>::default(), Greater);
    same_type(<Compare<U8, U4>>::default(), Greater);
    same_type(<Compare<U8, U5>>::default(), Greater);
    same_type(<Compare<U8, U6>>::default(), Greater);
    same_type(<Compare<U8, U7>>::default(), Greater);
    same_type(<Compare<U8, U8>>::default(), Equal);
}

#[test]
fn orderings_agree_with_their_values() {
    assert_eq!(<Compare<U3, U5>>::ORDERING, Some(std::cmp::Ordering::Less));
    assert_eq!(<Compare<U5, U5>>::ORDERING, Some(std::cmp::Ordering::Equal));
    assert_eq!(
        <Compare<U9, U5>>::ORDERING,
        Some(std::cmp::Ordering::Greater)
    );
    // Wide numbers, where the low digit must not outvote the high ones.
    assert_eq!(
        <Compare<U31, U32>>::ORDERING,
        Some(std::cmp::Ordering::Less)
    );
    assert_eq!(
        <Compare<U33, U32>>::ORDERING,
        Some(std::cmp::Ordering::Greater)
    );
    assert_eq!(
        <Compare<U64, U64>>::ORDERING,
        Some(std::cmp::Ordering::Equal)
    );
}

#[test]
fn a_less_than_bound_accepts_smaller_numbers() {
    assert_eq!(needs_proof::<U5, U0>(), 0);
    assert_eq!(needs_proof::<U5, U4>(), 4);
    assert_eq!(needs_proof::<U64, U33>(), 33);
    // `needs_proof::<U5, U5>()` does not compile: 5 is not less than 5.
}

/// Comparisons whose high digits agree, so the low digit decides.
///
/// The single-digit grid elsewhere reaches most of `StaticCmp`'s table, but a
/// digit-pair entry's `BreakTie` argument only matters when the *higher*
/// digits compare `Equal` — and no comparison in the suite had an equal
/// prefix with a `D0` low digit, leaving those entries unreached. These are
/// `8+j` against `8+k` over the full square, so every low-digit pair decides
/// a comparison.
#[test]
fn comparison_when_the_high_digits_agree() {
    same_type(<Compare<U8, U8>>::default(), Equal);
    same_type(<Compare<U8, U9>>::default(), Less);
    same_type(<Compare<U8, U10>>::default(), Less);
    same_type(<Compare<U8, U11>>::default(), Less);
    same_type(<Compare<U8, U12>>::default(), Less);
    same_type(<Compare<U8, U13>>::default(), Less);
    same_type(<Compare<U8, U14>>::default(), Less);
    same_type(<Compare<U8, U15>>::default(), Less);
    same_type(<Compare<U9, U8>>::default(), Greater);
    same_type(<Compare<U9, U9>>::default(), Equal);
    same_type(<Compare<U9, U10>>::default(), Less);
    same_type(<Compare<U9, U11>>::default(), Less);
    same_type(<Compare<U9, U12>>::default(), Less);
    same_type(<Compare<U9, U13>>::default(), Less);
    same_type(<Compare<U9, U14>>::default(), Less);
    same_type(<Compare<U9, U15>>::default(), Less);
    same_type(<Compare<U10, U8>>::default(), Greater);
    same_type(<Compare<U10, U9>>::default(), Greater);
    same_type(<Compare<U10, U10>>::default(), Equal);
    same_type(<Compare<U10, U11>>::default(), Less);
    same_type(<Compare<U10, U12>>::default(), Less);
    same_type(<Compare<U10, U13>>::default(), Less);
    same_type(<Compare<U10, U14>>::default(), Less);
    same_type(<Compare<U10, U15>>::default(), Less);
    same_type(<Compare<U11, U8>>::default(), Greater);
    same_type(<Compare<U11, U9>>::default(), Greater);
    same_type(<Compare<U11, U10>>::default(), Greater);
    same_type(<Compare<U11, U11>>::default(), Equal);
    same_type(<Compare<U11, U12>>::default(), Less);
    same_type(<Compare<U11, U13>>::default(), Less);
    same_type(<Compare<U11, U14>>::default(), Less);
    same_type(<Compare<U11, U15>>::default(), Less);
    same_type(<Compare<U12, U8>>::default(), Greater);
    same_type(<Compare<U12, U9>>::default(), Greater);
    same_type(<Compare<U12, U10>>::default(), Greater);
    same_type(<Compare<U12, U11>>::default(), Greater);
    same_type(<Compare<U12, U12>>::default(), Equal);
    same_type(<Compare<U12, U13>>::default(), Less);
    same_type(<Compare<U12, U14>>::default(), Less);
    same_type(<Compare<U12, U15>>::default(), Less);
    same_type(<Compare<U13, U8>>::default(), Greater);
    same_type(<Compare<U13, U9>>::default(), Greater);
    same_type(<Compare<U13, U10>>::default(), Greater);
    same_type(<Compare<U13, U11>>::default(), Greater);
    same_type(<Compare<U13, U12>>::default(), Greater);
    same_type(<Compare<U13, U13>>::default(), Equal);
    same_type(<Compare<U13, U14>>::default(), Less);
    same_type(<Compare<U13, U15>>::default(), Less);
    same_type(<Compare<U14, U8>>::default(), Greater);
    same_type(<Compare<U14, U9>>::default(), Greater);
    same_type(<Compare<U14, U10>>::default(), Greater);
    same_type(<Compare<U14, U11>>::default(), Greater);
    same_type(<Compare<U14, U12>>::default(), Greater);
    same_type(<Compare<U14, U13>>::default(), Greater);
    same_type(<Compare<U14, U14>>::default(), Equal);
    same_type(<Compare<U14, U15>>::default(), Less);
    same_type(<Compare<U15, U8>>::default(), Greater);
    same_type(<Compare<U15, U9>>::default(), Greater);
    same_type(<Compare<U15, U10>>::default(), Greater);
    same_type(<Compare<U15, U11>>::default(), Greater);
    same_type(<Compare<U15, U12>>::default(), Greater);
    same_type(<Compare<U15, U13>>::default(), Greater);
    same_type(<Compare<U15, U14>>::default(), Greater);
    same_type(<Compare<U15, U15>>::default(), Equal);
}
