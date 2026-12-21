//! Positive controls for `compile_fail.rs`: `#[subcrate]` cases that must
//! compile.
//!
//! Each `pass_*` module is one or more `fail_*` cases without the step that
//! makes them fail, or a check that the cases are built against the `entype`
//! they assume. Without them, `compile_fail.rs` could pass vacuously: were the
//! crate's bounds to regress into rejecting everything, or were `entype` built
//! without a feature a case depends on, every `fail_*` case would still fail.
//! This package's build script compiles each case, and the test at the end
//! links and runs them.

use subcrate::subcrate;

/// Positive control for `fail_lt_not_less`: 4 is less than 5.
#[subcrate(::entype)]
mod pass_lt_ok {
    use entype::algebra::{IsLess, NatCmp, U4, U5};
    use entype::nat::{Nat, Static};

    fn below<A: Static + NatCmp<B>, B: Nat>() -> usize
    where
        <A as NatCmp<B>>::Out: IsLess,
    {
        A::USIZE
    }

    pub fn get() -> usize {
        below::<U4, U5>()
    }
}

/// Positive control for `fail_label_deserialize_*`: an `Array` of static length
/// does deserialize. Without `serde` on in the `entype` the cases are built
/// against, those cases would fail for the wrong reason, and this one catches
/// it.
#[subcrate(::entype, ::serde_json)]
mod pass_static_deserializes {
    use entype::algebra::U3;
    use entype::array::Array;

    pub fn read(json: &str) -> i32 {
        let array: Array<U3, i32> = serde_json::from_str(json).unwrap();
        array.iter().sum()
    }
}

/// Positive control for `fail_label_context_lifetime`: with one lifetime, the
/// contexts are the same and the sum compiles.
#[subcrate(::entype)]
mod pass_label_context_lifetime {
    use entype::algebra::{NatAdd, U0, U1};
    use entype::entype;
    use entype::nat::__private::Dynamic;
    use entype::nat::Nat;
    use entype::scope::__private::{Ctx, RootKey};

    fn sum<'a>(x: Dynamic<Ctx<'a, RootKey>, U0>, y: Dynamic<Ctx<'a, RootKey>, U1>) -> usize {
        x.nat_add(y).value()
    }

    /// No parameters, so the root key: two labels of one context.
    #[entype]
    pub fn run() -> usize {
        let x = entype!({ 2 });
        let y = entype!({ 3 });
        sum(x, y)
    }
}

/// Positive controls for the `fail_entype_*` cases: each without its last step.
#[subcrate(::entype)]
mod pass_entype_controls {
    use entype::algebra::{NatAdd, U0};
    use entype::entype;
    use entype::nat::__private::Dynamic;
    use entype::nat::Nat;
    use entype::scope::__private::site::{End, S7, S15};
    use entype::scope::__private::{Ctx, SiteKey};

    /// Gives its callback its label. The callback's type spells the label's
    /// type out by hand, with the hidden `Dynamic`: the key `id = 7` gives,
    /// and the block's first slot. `#[entype]` itself writes no label's type
    /// into a signature.
    #[entype(id = 7)]
    fn with_label(
        v: usize,
        g: impl for<'h> FnOnce(Dynamic<Ctx<'h, SiteKey<S15<S7<End>>>>, U0>) -> usize,
    ) -> usize {
        let n = entype!(v);
        g(n)
    }

    /// Recursion that passes on its caller's label, not its own.
    #[entype(N + K)]
    fn down<N>(n: N, depth: usize) -> usize {
        let k = entype!(K @ depth);
        let here = n.nat_add(k).value();
        if depth == 0 {
            here
        } else {
            here + down(n, depth - 1)
        }
    }

    /// With the bound, a generic function adds its own label to its caller's.
    #[entype(N + K)]
    fn widen<N>(n: N, extra: usize) -> usize {
        let k = entype!(K @ extra);
        n.nat_add(k).value()
    }

    #[entype]
    pub fn run(v: usize) -> usize {
        // A label used in the block that binds it, and a plain value out.
        let kept = {
            let n = entype!({ 1 });
            n.nat_add(n).value()
        };
        // A block in a loop: fine while each label stays in its round.
        let mut total = kept;
        for i in 0..3 {
            let n = entype!(i);
            total += n.nat_add(n).value(); // 0 + 2 + 4
        }
        // Sibling blocks, each with labels of its own.
        {
            let a = entype!(v);
            total += a.value();
        }
        {
            let b = entype!(v);
            total += b.value();
        }
        // Two calls' labels, each in its own callback, and a nested `fn`
        // with a `#[entype]` of its own.
        #[entype]
        fn inner(v: usize) -> usize {
            let n = entype!(v);
            n.value()
        }
        let n = entype!(v);
        total
            + with_label(1, |a| a.nat_add(a).value())
            + with_label(2, |b| b.value())
            + inner(v)
            + n.value()
            + down(n, 2) // (v + 2) + (v + 1) + v
            + widen(n, 2)
    }
}

/// `#[entype]` leaves the signature as written, so a lowercase name in one of
/// its types means what it means without the attribute: a type such as
/// `c_int`, a lowercase type alias, a parameter's name in a function pointer
/// type. Only the attribute's arguments name labels.
#[subcrate(::entype)]
mod pass_entype_signature_kept_as_written {
    use core::ffi::c_int;
    use entype::algebra::U1;
    use entype::entype;
    use entype::nat::Nat;

    #[allow(non_camel_case_types)]
    type idx = usize;

    #[entype]
    fn where_alias<T>(t: T, v: usize) -> usize
    where
        T: Into<idx>,
    {
        let n = entype!(v);
        t.into() + n.value()
    }

    #[entype]
    fn bound_ffi<F: Fn(c_int) -> c_int>(f: F, v: usize) -> usize {
        let n = entype!(v);
        f(1) as usize + n.value()
    }

    #[entype]
    fn impl_ffi(x: impl Into<c_int>, v: usize) -> usize {
        let n = entype!(v);
        x.into() as usize + n.value()
    }

    #[entype]
    fn callback<F>(f: F, v: usize) -> usize
    where
        F: Fn(fn(count: usize) -> usize) -> usize,
    {
        let n = entype!(v);
        f(|c| c) + n.value()
    }

    /// With a label named in the arguments as well.
    #[entype(N + K)]
    fn generic_ffi<N: Nat>(n: N, f: fn(c_int) -> idx, v: usize) -> usize {
        let k = entype!(K @ v);
        n.nat_add(k).value() + f(2)
    }

    pub fn run() -> usize {
        where_alias(1usize, 2)
            + bound_ffi(|x| x, 3)
            + impl_ffi(4i32, 5)
            + callback(|g| g(6), 7)
            + generic_ffi(U1::default(), |x| x as usize, 3)
    }
}

/// Labels bound first go into a tuple, an array and a struct, and come out
/// again: one label may fill an array and a struct update, as a new one
/// beside other elements or fields cannot
/// (`fail_entype_with_another_element_in_an_array`,
/// `fail_entype_in_a_struct_update`).
#[subcrate(::entype)]
mod pass_entype_bound_first {
    use entype::entype;
    use entype::nat::Nat;

    pub struct Pair<A, B> {
        pub a: A,
        pub b: B,
    }

    #[entype]
    pub fn run(v: usize, w: usize) -> usize {
        let n = entype!(v);
        let m = entype!(w);
        let (x, a) = (1usize, n);
        let [c, d] = [n, n]; // one label, one type
        let Pair { a: e, b } = Pair { a: m, b: 1usize };
        let p = Pair {
            a: n,
            ..Pair { a: n, b: 2usize }
        };
        a.value() + x + c.value() + d.value() + e.value() + b + p.a.value() + p.b
    }
}

/// Positive control for `fail_entype_in_expression`,
/// `fail_entype_in_a_method_of_a_value` and
/// `fail_entype_two_calls_in_a_tuple_are_two_labels`: `entype!` as an element
/// of a tuple, a field of a struct literal, an argument of a call and of a
/// method called on a name, in a `let`, an assignment and the block's last
/// expression; two calls in one tuple combine like any two labels.
#[subcrate(::entype)]
mod pass_entype_in_parts_of_a_value {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Nat;

    pub struct Pair<A, B> {
        pub a: A,
        pub b: B,
    }

    fn same<T>(_: T, _: T) {}

    #[entype]
    pub fn run(v: usize, w: usize) -> usize {
        let (x, a) = (1usize, entype!(v));
        let (n, m) = (entype!(v), entype!(w));
        same(n.nat_add(m), m.nat_add(n));
        let Pair { a: b, b: y } = Pair {
            a: entype!(w),
            b: 2usize,
        };
        let s = Some(entype!(v));
        let mut total = x + a.value() + b.value() + y;
        total += n.nat_add(entype!({ 1 })).value();
        total + s.unwrap().nat_add(m).value()
    }
}

/// Positive control for the `fail_operator_*` cases: each without the step
/// that fails. A difference the types prove, a caller's number on the left
/// of a bound, of `+` and of the method, `+` in generic code from a `NatAdd`
/// bound, and `*n` for `usize` arithmetic.
#[subcrate(::entype)]
mod pass_operators {
    use entype::algebra::{NatAdd, Sum, U0, U1};
    use entype::entype;
    use entype::nat::Nat;

    #[entype(N + K)]
    fn widen<N>(n: N, v: usize) -> usize {
        let k = entype!(K @ v);
        (n + k).value() - n.nat_add(k).value() + (n + k).value()
    }

    fn sum<N: NatAdd<M>, M: Nat>(n: N, m: M) -> Sum<N, M> {
        n + m
    }

    #[entype]
    pub fn run(x: usize, y: usize) -> usize {
        let a = entype!(x);
        let b = entype!(y);
        let _: U1 = U1 - U0;
        let back = a + b - b;
        back.value() + widen(a, 2) + sum(a, b).value() + (*a + 1)
    }
}

#[test]
fn positive_controls_link_and_run() {
    assert_eq!(pass_lt_ok::get(), 4);
    assert_eq!(
        pass_entype_in_parts_of_a_value::run(3, 5),
        1 + 3 + 5 + 2 + (3 + 1) + (3 + 5)
    );
    assert_eq!(pass_static_deserializes::read("[1, 2, 3]"), 6);
    assert_eq!(
        pass_entype_bound_first::run(3, 5),
        3 + 1 + 3 + 3 + 5 + 1 + 3 + 2
    );
    assert_eq!(pass_label_context_lifetime::run(), 5);
    assert_eq!(pass_operators::run(3, 4), 3 + 5 + 7 + 4);
    assert_eq!(
        pass_entype_signature_kept_as_written::run(),
        3 + 4 + 9 + 13 + (1 + 3 + 2)
    );
    assert_eq!(
        pass_entype_controls::run(5),
        2 + 6 + 5 + 5 + 2 + 2 + 5 + 5 + (7 + 6 + 5) + 7
    );
}
