//! A function's body that binds labels is a block like any other under
//! `#[entype]`, with a place of its own. What the body may do stays what a
//! function's body may do: `return`, `?`, borrows and moves of its
//! arguments, `async`, `#[track_caller]` and the rest.
#![cfg(all(feature = "alloc", feature = "macros"))]

use entype::algebra::NatAdd;
use entype::entype;
use entype::nat::Nat;

#[entype]
fn returns_early(v: usize) -> Result<usize, String> {
    let n = entype!(v);
    if v == 0 {
        return Err("zero".into());
    }
    let parsed: usize = "7".parse().map_err(|_| String::new())?;
    Ok(n.nat_add(n).value() + parsed)
}

#[entype]
fn borrows_its_argument<'a>(words: &'a [String], _other: &str, at: usize) -> &'a str {
    let n = entype!(at);
    &words[n.value()]
}

#[entype]
fn elided(words: &[String], at: usize) -> &str {
    let n = entype!(at);
    &words[n.value()]
}

#[entype]
fn changes_its_arguments(mut total: usize, out: &mut Vec<usize>, (a, b): (usize, usize)) {
    let n = entype!(a);
    total += n.value() + b;
    out.push(total);
}

#[entype]
fn an_argument_with_the_labels_name(n: usize) -> usize {
    let n = entype!(n + 1);
    n.value()
}

#[entype]
fn returns_impl_trait(v: usize) -> impl Iterator<Item = usize> {
    let n = entype!(v);
    0..n.value()
}

#[entype]
async fn is_async(v: usize) -> usize {
    let n = entype!(v);
    core::future::ready(n.value()).await
}

#[entype]
const fn is_const(v: usize) -> usize {
    v
}

#[entype]
#[track_caller]
fn tracks_its_caller(v: usize) -> u32 {
    let n = entype!(v);
    core::panic::Location::caller().line() + n.value() as u32
}

#[entype]
unsafe fn is_unsafe(p: *const usize) -> usize {
    let n = entype!(unsafe { *p });
    n.value()
}

#[entype]
fn never_returns(v: usize) -> ! {
    let n = entype!(v);
    panic!("{}", n.value())
}

#[entype]
fn generic<T, F: Fn(usize) -> T>(f: F, v: usize) -> Vec<T>
where
    T: Clone + core::fmt::Debug,
{
    let n = entype!(v);
    (0..n.value()).map(&f).collect()
}

struct Counter(usize);

impl Counter {
    #[entype]
    fn bump(&mut self, by: usize) -> &mut Self {
        let n = entype!(by);
        self.0 += n.value();
        self
    }

    #[entype]
    fn take(self) -> usize {
        let n = entype!(self.0);
        n.value()
    }
}

trait Shape {
    fn area(&self) -> usize;
}

impl Shape for Counter {
    #[entype]
    fn area(&self) -> usize {
        let n = entype!(self.0);
        n.mul_self()
    }
}

trait MulSelf {
    fn mul_self(self) -> usize;
}
impl<N: Nat> MulSelf for N {
    fn mul_self(self) -> usize {
        self.value() * self.value()
    }
}

#[entype(N + K)]
fn mixes_with_its_caller<N>(n: N, extra: usize) -> Option<usize> {
    let k = entype!(K @ extra);
    let sum = n.nat_add(k).value();
    if sum == 0 {
        return None;
    }
    Some(sum)
}

#[entype]
fn calls_it(v: usize) -> usize {
    let n = entype!(v);
    for round in 0..3 {
        let k = entype!(round);
        if round == 1 {
            continue;
        }
        if n.nat_add(k).value() > 100 {
            break;
        }
    }
    mixes_with_its_caller(n, 2).unwrap_or(0)
}

fn block_on<F: core::future::Future>(f: F) -> F::Output {
    use core::task::{Context, Poll, Waker};
    let mut f = core::pin::pin!(f);
    match f.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(v) => v,
        Poll::Pending => unreachable!(),
    }
}

#[test]
fn a_body_with_labels_behaves_as_a_body() {
    assert_eq!(returns_early(0), Err("zero".into()));
    assert_eq!(returns_early(2), Ok(11));
    let words = ["a".to_string(), "b".to_string()];
    assert_eq!(borrows_its_argument(&words, "", 1), "b");
    assert_eq!(elided(&words, 0), "a");
    let mut out = Vec::new();
    changes_its_arguments(1, &mut out, (2, 3));
    assert_eq!(out, [6]);
    assert_eq!(an_argument_with_the_labels_name(4), 5);
    assert_eq!(returns_impl_trait(3).count(), 3);
    assert_eq!(block_on(is_async(4)), 4);
    assert_eq!(is_const(4), 4);
    assert_eq!(tracks_its_caller(1), line!() + 1);
    assert_eq!(unsafe { is_unsafe(&9) }, 9);
    assert!(std::panic::catch_unwind(|| never_returns(1)).is_err());
    assert_eq!(generic(|i| i * 2, 3), [0, 2, 4]);
    let mut c = Counter(1);
    assert_eq!(c.bump(2).bump(3).0, 6);
    assert_eq!(c.area(), 36);
    assert_eq!(c.take(), 6);
    assert_eq!(calls_it(3), 5);
}

#[entype]
fn reborrows(v: &mut Vec<u32>, at: usize) -> &mut u32 {
    let n = entype!(at);
    v.push(1);
    &mut v[n.value()]
}

struct S {
    a: Vec<u32>,
    b: String,
}

#[entype]
fn field(s: &mut S, at: usize) -> (&mut u32, &str) {
    let n = entype!(at);
    (&mut s.a[n.value()], &s.b)
}

#[entype]
fn partial(s: S, at: usize) -> Vec<u32> {
    let n = entype!(at);
    let mut a = s.a;
    a.truncate(n.value());
    a
}

#[entype]
fn dynret<'a>(v: &'a [u32], at: usize) -> Box<dyn Iterator<Item = &'a u32> + 'a> {
    let n = entype!(at);
    Box::new(v.iter().take(n.value()))
}

#[entype]
fn coerces(at: usize) -> Box<dyn core::fmt::Debug> {
    let n = entype!(at);
    if at == 0 {
        return Box::new("zero");
    }
    Box::new(n.value())
}

#[entype]
fn simple(at: usize) -> Simple {
    let n = entype!(at);
    Simple(n.value())
}
#[derive(Debug)]
struct Simple(usize);

#[test]
fn a_body_with_labels_borrows_and_moves_as_a_body() {
    let mut v = vec![1, 2];
    *reborrows(&mut v, 0) = 5;
    assert_eq!(v, [5, 2, 1]);
    let mut s = S {
        a: vec![1, 2],
        b: "x".into(),
    };
    *field(&mut s, 1).0 = 7;
    assert_eq!(partial(s, 1), [1]);
    assert_eq!(dynret(&v, 2).count(), 2);
    assert_eq!(format!("{:?}", coerces(3)), "3");
    assert_eq!(simple(2).0, 2);
}
