//! The generated crates of `arith`.
//!
//! For each operation and width there are two crates per library. The arith
//! crate makes `n` checks like `check::<Sum<A, B>, C>()`, which only compile
//! if the sum of `A` and `B` works out to the type `C`. The control crate
//! names the same types, `mention::<(A, B, C)>()`, with no arithmetic. The
//! difference in compile time is the cost of the arithmetic.
//!
//! Operands come from a fixed seed per point, so every run checks the same
//! numbers, and entype and typenum check the same ones.

use crate::common::Point;
use std::fmt::Write;

/// An operation on two static numbers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Min,
    Max,
    Cmp,
}

impl Op {
    pub const ALL: [Op; 6] = [Op::Add, Op::Sub, Op::Mul, Op::Min, Op::Max, Op::Cmp];

    pub fn name(self) -> &'static str {
        match self {
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mul => "mul",
            Op::Min => "min",
            Op::Max => "max",
            Op::Cmp => "cmp",
        }
    }

    /// The widths measured: 8 to 48 bits, and 64 too for `add` and `mul`,
    /// which the charts of polynomials also draw.
    pub fn bits(self) -> &'static [u32] {
        match self {
            Op::Add | Op::Mul => &[8, 16, 32, 48, 64],
            _ => &[8, 16, 32, 48],
        }
    }

    /// The operation's name in entype and in typenum.
    fn names(self) -> (&'static str, &'static str) {
        match self {
            Op::Add => ("Sum", "Sum"),
            Op::Sub => ("Diff", "Diff"),
            Op::Mul => ("Prod", "Prod"),
            Op::Min => ("Min", "Minimum"),
            Op::Max => ("Max", "Maximum"),
            Op::Cmp => ("Compare", "Compare"),
        }
    }
}

/// splitmix64: a small deterministic generator.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number in `0..n`; `n` is at most `2^64`.
    pub fn below(&mut self, n: u128) -> u128 {
        u128::from(self.next()) % n
    }

    /// A number below `2^bits`.
    pub fn bits(&mut self, bits: u32) -> u128 {
        self.below(1u128 << bits)
    }

    /// Used by `arith-poly`, which shares this module.
    #[allow(dead_code)]
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.below(i as u128 + 1) as usize);
        }
    }
}

/// The type of `n`, as entype writes it: base 8, lowest digit outermost.
pub fn numeral(n: u128) -> String {
    let mut digits = Vec::new();
    let mut m = n;
    while m > 0 {
        digits.push(m % 8);
        m /= 8;
    }
    let mut s = String::new();
    for d in &digits {
        write!(s, "D{d}<").unwrap();
    }
    s.push('Z');
    s.push_str(&">".repeat(digits.len()));
    s
}

/// The type of `n` as typenum writes it: binary, highest bit innermost.
pub fn typenum_numeral(n: u128) -> String {
    let mut s = String::from("UTerm");
    for i in (0..128 - n.leading_zeros()).rev() {
        s = format!("UInt<{s}, B{}>", (n >> i) & 1);
    }
    s
}

/// The library a crate's checks are written for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lib {
    Entype,
    Typenum,
}

fn ordering(a: u128, b: u128) -> &'static str {
    match a.cmp(&b) {
        std::cmp::Ordering::Less => "Less",
        std::cmp::Ordering::Equal => "Equal",
        std::cmp::Ordering::Greater => "Greater",
    }
}

/// One check: the expression and what it must work out to, and the plain
/// types the control names instead.
struct Check {
    expr: String,
    expected: String,
    mention: Vec<String>,
}

/// The seed of a point, the same for its crates and both libraries. It is
/// what it was before the bench was cut down, so the crates are too.
fn seed(p: Point) -> u64 {
    u64::from(p.bits) << 8 | p.op as u64
}

/// The two operands of the next check of `p`.
fn operands(p: Point, rng: &mut Rng) -> (u128, u128) {
    let bits = p.bits;
    match p.op {
        Op::Add | Op::Min | Op::Max => (rng.bits(bits), rng.bits(bits)),
        Op::Sub => {
            let (x, y) = (rng.bits(bits), rng.bits(bits));
            (x.max(y), x.min(y))
        }
        Op::Mul => (rng.bits(bits / 2), rng.bits(bits / 2)),
        Op::Cmp => {
            let a = rng.bits(bits);
            // One in four equal, so all three answers come up.
            let b = if rng.below(4) == 0 { a } else { rng.bits(bits) };
            (a, b)
        }
    }
}

/// The next check of `p`, for `lib`.
fn make(p: Point, lib: Lib, rng: &mut Rng) -> Check {
    let (a, b) = operands(p, rng);
    let number = match lib {
        Lib::Entype => numeral,
        Lib::Typenum => typenum_numeral,
    };
    let expected = match p.op {
        Op::Add => number(a + b),
        Op::Sub => number(a - b),
        Op::Mul => number(a * b),
        Op::Min => number(a.min(b)),
        Op::Max => number(a.max(b)),
        Op::Cmp => ordering(a, b).into(),
    };
    let name = match lib {
        Lib::Entype => p.op.names().0,
        Lib::Typenum => p.op.names().1,
    };
    let (a, b) = (number(a), number(b));
    Check {
        expr: format!("{name}<{a}, {b}>"),
        mention: vec![a, b, expected.clone()],
        expected,
    }
}

/// What every generated crate starts with.
fn prelude(header: &str, lib: Lib) -> String {
    let uses = match lib {
        Lib::Entype => "use entype::algebra::*;",
        Lib::Typenum => "use typenum::*;",
    };
    format!(
        "//! Generated by entype-bench: {header}.\n\
         #![allow(dead_code, unused_imports)]\n\
         {uses}\n\
         \n\
         /// `A: Same<B>` holds when `A` and `B` are one type.\n\
         pub trait Same<B> {{}}\n\
         impl<T> Same<T> for T {{}}\n\
         fn check<A: Same<B>, B>() {{}}\n\
         fn mention<T>() {{}}\n"
    )
}

/// The source of the arith crate (`control == false`) or of its control.
pub fn source(p: Point, n: usize, control: bool, lib: Lib) -> String {
    let kind = if control {
        "control, no arithmetic"
    } else {
        "arith"
    };
    let library = match lib {
        Lib::Entype => "entype",
        Lib::Typenum => "typenum",
    };
    let header = format!(
        "{} with {} bits, {n} checks, {kind}, {library}",
        p.op.name(),
        p.bits
    );
    let mut s = prelude(&header, lib);
    // The same seed for both crates of a point, so they name the same types.
    let mut rng = Rng::new(seed(p));
    s.push_str("\npub fn checks() {\n");
    for _ in 0..n {
        let c = make(p, lib, &mut rng);
        if control {
            writeln!(s, "    mention::<({},)>();", c.mention.join(", ")).unwrap();
        } else {
            writeln!(s, "    check::<{}, {}>();", c.expr, c.expected).unwrap();
        }
    }
    s.push_str("}\n");
    s
}
