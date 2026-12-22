//! `+`, `-` and `*` on numbers, from `core::ops`: each has the type and the
//! value of the method of the same name, on static numbers, labels, and the
//! two mixed, and generic code gets them from its `NatAdd`, `NatSub` and
//! `NatMul` bounds. `==`, `!=`, `<`, `>`, `<=` and `>=` compare any two
//! numbers by their values. The numerals are values too.

use entype::algebra::{Diff, NatAdd, NatMul, NatSub, Prod, Sum, U0, U1, U2, U3, U4, U5, U6, U7, Z};
use entype::nat::Nat;
#[cfg(feature = "macros")]
use entype::nat::Static;

fn same_type<T>(_: T, _: T) {}

#[test]
fn numerals_are_values() {
    let _: U0 = U0;
    let _: Z = U0;
    let _: U7 = U7;
    assert_eq!(U5.value(), 5);
    assert_eq!(<U5 as Default>::default(), U5);
    // Beyond the aliases, a value comes from `default` or the constant
    // `Static::<S>`.
    #[cfg(feature = "macros")]
    {
        let hundred = <Static!(100)>::default();
        assert_eq!(hundred.value(), 100);
        same_type(*Static::<Static!(100)>, hundred);
    }
}

#[test]
fn static_operators() {
    let _: U7 = U3 + U4;
    let _: U6 = U2 * U3;
    let _: U1 = U4 - U3;
    let _: U0 = U4 - U4;
    let _: U0 = U5 * U0;
    // Precedence and grouping are Rust's.
    let _: U7 = U1 + U2 * U3;
    #[cfg(feature = "macros")]
    {
        let _: Static!(9) = (U1 + U2) * U3;
        let _: Static!(64) = U4 * U4 * U4;
    }
    // The same type and value as the methods and the aliases.
    same_type(U3 + U4, U3.nat_add(U4));
    same_type(U2 * U3, U2.nat_mul(U3));
    same_type(U5 - U2, U5.nat_sub(U2));
    let _: Sum<U3, U4> = U3 + U4;
    let _: Prod<U2, U3> = U2 * U3;
    let _: Diff<U5, U2> = U5 - U2;
    assert_eq!((U3 + U4).value(), 7);
    #[cfg(feature = "macros")]
    assert_eq!(<Static!(100)>::default() * U3 - U7, 293);
}

#[test]
fn comparisons_of_any_two_numbers() {
    // Two static numbers of different types compare by their values.
    assert!(U3 != U4 && U3 < U4 && U4 > U3 && U3 <= U4 && U4 >= U4);
    assert!(U0 == Z && U3 == U3 && U2 + U2 == U4);
    assert_eq!(U3.partial_cmp(&U5), Some(core::cmp::Ordering::Less));
    // With a `usize`, a literal included, on the right.
    assert!(U3 == 3 && U3 != 4 && U3 < 4 && U3 > 2usize);
    // `Eq` within one type.
    fn eq<T: Eq>(a: T, b: T) -> bool {
        a == b
    }
    assert!(eq(U5, U5));
}

/// A comparison in generic code is a bound on `PartialOrd` (or `PartialEq`),
/// which every two numbers have.
fn at_least<N: Nat + PartialOrd<M>, M: Nat>(n: N, m: M) -> bool {
    n >= m
}

/// A comparison with a sum, by `+` from the `NatAdd` bound.
fn sum_is<N: NatAdd<M>, M: Nat, K: Nat>(n: N, m: M, k: K) -> bool
where
    Sum<N, M>: PartialEq<K>,
{
    n + m == k
}

#[test]
fn comparisons_in_generic_code() {
    assert!(at_least(U4, U3) && !at_least(U3, U4) && at_least(U3, U3));
    assert!(sum_is(U2, U3, U5) && !sum_is(U2, U3, U4));
}

#[test]
fn numbers_with_usize() {
    // `*n` is the value, for plain `usize` arithmetic.
    assert_eq!(*U3 + 1, 4);
    assert_eq!(*(U3 * U2) - 1, 5);
    assert!(U3 < 4 && U3 == 3);
}

/// Generic code bounds on the `Nat*` traits; the methods give what the
/// operators give.
fn method_sum<N: NatAdd<M>, M: Nat>(n: N, m: M) -> Sum<N, M> {
    n.nat_add(m)
}

/// `+` in generic code: `NatAdd` has `Add` as a supertrait, with a number as
/// its `Output`.
fn operator_sum<N: NatAdd<M>, M: Nat>(n: N, m: M) -> Sum<N, M> {
    n + m
}

/// `*` and `-` the same way.
fn twice_minus<N>(n: N) -> Diff<Prod<N, U2>, N>
where
    N: NatMul<U2>,
    Prod<N, U2>: NatSub<N>,
{
    n * U2 - n
}

#[test]
fn generic_code_on_static_numbers() {
    let _: U7 = method_sum(U3, U4);
    let _: U7 = operator_sum(U3, U4);
    let _: U5 = twice_minus(U5);
}

#[cfg(feature = "macros")]
mod labeled {
    use super::*;
    use entype::algebra::NatMax;
    use entype::entype;
    use entype::poly::Poly;

    #[entype]
    #[test]
    fn labels() {
        let n = entype!({ 3 });
        let m = entype!({ 4 });
        // The same type and value as the methods.
        same_type(n + m, n.nat_add(m));
        same_type(n * m, n.nat_mul(m));
        same_type(n + m - m, n.nat_add(m).nat_sub(m));
        // The normal form: order and grouping do not matter.
        same_type(n + m, m + n);
        same_type((n + m) * U2, n * U2 + U2 * m);
        same_type(n + m + n, U2 * n + m);
        // What cancels gives the simplest type.
        same_type(n + m - m, n);
        same_type(n + U0, n);
        same_type(U1 * n, n);
        let _: U3 = n + U3 - n;
        let _: U0 = n - n;
        let _: U0 = n * U0;
        assert_eq!((n + m).value(), 7);
        assert_eq!((n * m + U1).value(), 13);
        assert_eq!(((n + m) * n - n * n).value(), 12);
        assert_eq!(*n + *m, 7);
    }

    #[entype]
    #[test]
    fn labels_of_two_blocks() {
        let n = entype!({ 3 });
        let total = {
            let k = entype!({ 5 });
            // A number of the inner block's context, with `n` as constant.
            let sum = k + n;
            same_type(sum, n + k);
            // No label of the inner block left: `n`'s type again.
            same_type(sum - k, n);
            (sum * U2).value()
        };
        assert_eq!(total, 16);
    }

    #[entype]
    #[test]
    fn mixed_with_generic_code() {
        let n = entype!({ 3 });
        let m = entype!({ 4 });
        same_type(method_sum(n, m), n + m);
        same_type(operator_sum(n, m), n + m);
        same_type(operator_sum(U2, n), n + U2);
        same_type(twice_minus(n), n);
        assert_eq!(twice_minus(n + m).value(), 7);
    }

    /// A function's own label, mixed with its caller's number through a
    /// bound the attribute's arguments state, as in `scope`'s docs, then
    /// with operators on its own labels.
    #[entype(N + K)]
    fn widen<N>(n: N, extra: usize) -> usize {
        let k = entype!(K @ extra);
        let own = k * U2 + k; // only the function's labels: no bound
        (n + k).value() + own.value()
    }

    /// A chain: `+` then `-`, each from a bound of `N + K - K`; the result has
    /// the caller's value, in the type `Diff<Sum<N, K>, K>`.
    #[entype(N + K - K)]
    fn back<N: Nat>(n: N, v: usize) -> usize {
        let k = entype!(K @ v);
        (n + k - k).value()
    }

    /// Operations of the function's labels alone inside an expression with
    /// the caller's number: `#[entype]` writes them in the bounds as the type
    /// the arithmetic gives, so `N + 2 * K` and the chain after it hold as
    /// written.
    #[entype(N + 2 * K, N + K * K - K * K, N * (K + 1), max(N + K, K))]
    fn own_terms<N: Nat>(n: N, v: usize) -> usize {
        let k = entype!(K @ v);
        let max = (n + k).max(k); // `NatMax`: a method
        (n + U2 * k).value() + (n + k * k - k * k).value() + (n * (k + U1)).value() + max.value()
    }

    /// Labels of two blocks, one inside the other, in one expression.
    #[entype(N + A * B, N + (A + B) * 2)]
    fn two_blocks<N: Nat>(n: N, x: usize, y: usize) -> usize {
        let a = entype!(A @ x);
        {
            let b = entype!(B @ y);
            (n + a * b).value() + (n + (a + b) * U2).value()
        }
    }

    /// Longer expressions of labels alone, of three blocks and two labels of
    /// one: the type `#[entype]` spells for each must be the one the
    /// arithmetic gives, or the body does not compile.
    #[entype(N + (A * B * C + A * A + 3 * B * B + C + 2), N * (J * K + K + J * J * A), N + (B + A - B))]
    fn three_blocks<N: Nat>(n: N, x: usize, y: usize, z: usize) -> usize {
        let a = entype!(A @ x);
        let j = entype!(J @ y);
        let k = entype!(K @ z);
        let mut total = (n * (j * k + k + j * j * a)).value();
        {
            let b = entype!(B @ y);
            total += (n + (b + a - b)).value();
            {
                let c = entype!(C @ z);
                total += (n + (a * b * c + a * a + U3 * b * b + c + U2)).value();
            }
        }
        total
    }

    #[entype]
    #[test]
    fn a_function_with_labels_of_its_own() {
        let n = entype!({ 3 });
        assert_eq!(widen(n, 2), 5 + 6);
        assert_eq!(widen(U4, 2), 6 + 6);
        assert_eq!(back(n, 2), 3);
        assert_eq!(back(U4, 2), 4);
        assert_eq!(own_terms(n, 2), 7 + 3 + 9 + 5);
        assert_eq!(own_terms(U1, 2), 5 + 1 + 3 + 3);
        assert_eq!(two_blocks(n, 2, 5), (3 + 10) + (3 + 14));
        // x = 2, y = 3, z = 5: a = 2, j = b = 3, k = c = 5.
        let first = 3 * (3 * 5 + 5 + 3 * 3 * 2);
        let second = 3 + 2;
        let third = 3 + (2 * 3 * 5 + 2 * 2 + 3 * 3 * 3 + 5 + 2);
        assert_eq!(three_blocks(n, 2, 3, 5), first + second + third);
    }

    #[entype]
    #[test]
    fn comparisons_of_labels() {
        let n = entype!({ 3 });
        let m = entype!({ 4 });
        // Two labels of one context, and a label with a static number: by
        // their values, whatever their types.
        assert!(n != m && n < m && m > n && n <= n + U0);
        assert!(n + m == U7 && U7 == m + n && U3 == n && n * U2 > m);
        assert!(n == 3 && n != 0 && n >= 3usize);
        assert!(n < 5);
        assert!(at_least(m, n) && !at_least(n, m) && at_least(n + m, U7));
        assert!(sum_is(n, m, U7) && sum_is(U3, U4, n + m));
        {
            // A label of an inner block and one of the outer.
            let k = entype!({ 3 });
            assert!(k == n && k < m && k + n == n * U2);
        }
    }

    #[entype]
    #[test]
    #[should_panic(expected = "the sum overflows usize")]
    fn the_operators_check_overflow() {
        let n = entype!(usize::MAX);
        let _ = n + U1;
    }

    #[entype]
    #[test]
    #[should_panic(expected = "the product overflows usize")]
    fn products_check_overflow() {
        let n = entype!(usize::MAX);
        let _ = n * U2;
    }

    #[entype]
    #[test]
    fn checks_at_run_time_still_apply() {
        let n = entype!({ 3 });
        let m = entype!({ 3 });
        // `==` compares the values only; `same_as` compares them too and
        // gives the type.
        assert!(m == n);
        let m: Poly<_, _> = m.same_as(n).unwrap();
        assert_eq!(n + m, n + n);
    }
}

/// Bounds that hold numbers `Static!` and `Nat!` work out from integers. With
/// `macros`, each is written as its digits, which rustc matches against the
/// bounds as written. Without it, they are `Sum`, `Prod` and the like, and
/// these bounds fail; so does `N: NatAdd<Sum<U1, U2>>` written by hand (see
/// the UI case `fail_bound_with_a_sum_to_work_out`).
#[cfg(feature = "macros")]
mod constants_in_bounds {
    use super::*;
    use entype::algebra::{NatMax, U4};

    fn hundred_more<N: NatAdd<Static!(100)>>(n: N) -> Sum<N, Static!(100)> {
        n + <Static!(100)>::default()
    }

    /// 64 is the last of the names `U0` to `U64`; 65 is past them.
    fn sixty_four_and_sixty_five_more<N>(n: N) -> usize
    where
        N: NatAdd<Static!(64)> + NatAdd<Static!(65)>,
    {
        (n + <Static!(64)>::default()).value() + (n + <Static!(65)>::default()).value()
    }

    fn a_million_more<N: NatAdd<Static!(1_000_000)>>(n: N) -> usize {
        (n + <Static!(1_000_000)>::default()).value()
    }

    /// `Nat!(N + 2 * 3)` is `Sum<N, U6>`, with `2 * 3` worked out.
    fn six_more<N: NatAdd<Nat!(2 * 3)>>(n: N) -> Nat!(N + 2 * 3) {
        let sum: Sum<N, U6> = n + U6;
        sum
    }

    fn three_more<N: NatAdd<Nat!(1 + 2)>>(n: N) -> Nat!(N + (1 + 2)) {
        n + U3
    }

    /// `max(2, 7) - min(3, 4)` is 4.
    fn at_least_four<N>(n: N) -> Nat!(max(N, max(2, 7) - min(3, 4)))
    where
        N: NatMax<Nat!(max(2, 7) - min(3, 4))>,
    {
        n.max(U4)
    }

    /// A sum over a type parameter in a bound of its own, as before.
    fn hundred_more_twice<N>(n: N) -> Nat!((N + 100) * 2)
    where
        N: NatAdd<Static!(100)>,
        Nat!(N + 100): NatMul<U2>,
    {
        (n + <Static!(100)>::default()) * U2
    }

    #[test]
    fn on_static_numbers() {
        let _: Static!(103) = hundred_more(U3);
        assert_eq!(sixty_four_and_sixty_five_more(U1), 65 + 66);
        assert_eq!(a_million_more(U2), 1_000_002);
        let _: U7 = six_more(U1);
        let _: U5 = three_more(U2);
        let _: U4 = at_least_four(U2);
        let _: U6 = at_least_four(U6);
        let _: Static!(206) = hundred_more_twice(U3);
    }

    #[entype::entype]
    #[test]
    fn on_labels() {
        let n = entype!({ 3 });
        same_type(hundred_more(n), n + <Static!(100)>::default());
        assert_eq!(sixty_four_and_sixty_five_more(n), 67 + 68);
        assert_eq!(a_million_more(n), 1_000_003);
        same_type(six_more(n), n + U6);
        same_type(three_more(n), n + U3);
        assert_eq!(hundred_more_twice(n).value(), 206);
    }
}
