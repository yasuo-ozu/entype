//! The generated crates of `arith-poly`: sums and products of polynomials in
//! labels.
//!
//! An operand is a polynomial in labels of one context: a sum of terms, each
//! a static coefficient times some labels, plus a static constant. A check
//! states what an operation on two of them works out to by writing the same
//! polynomial another way: its terms in another order and grouping, and the
//! factors of each term in another order. So a check holds only if the
//! arithmetic puts both into the same normal form; it never spells a form
//! out.
//!
//! The labels are entype's own: `Poly` numbers of the context
//! `Ctx<'static, RootKey>`, the one `#[entype]` gives a function with only
//! primitive parameters. The checks name label types, which users never
//! write, so the crates reach them through the hidden path
//! `entype::nat::__private::Dynamic`. With `k` labels, they are `0..k`.
//!
//! The control crate names the labels and coefficients of the same checks,
//! with no arithmetic. Operands come from a fixed seed per point, so every
//! run checks the same polynomials.
//!
//! The coefficients and constants have a width, the point's `bits`: a width
//! of `b` bits gives coefficients 1 to `2^b` and constants below `2^b`, for
//! `b` up to 64. A product of two 64-bit coefficients needs more than 128
//! bits, so a coefficient is a [`Coef`] of 256 bits.
//!
//! The labels, terms and degree of the operands come together, as a
//! [`Shape`]: a small one, `2:2:1`, with 50 checks per crate, and a large
//! one, `8:8:4`, with 10: a product at `8:8:4` with 64-bit coefficients takes
//! about 145 MiB of the compiler's memory per check.

use crate::sources::{Rng, numeral};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::sync::OnceLock;

/// An operation on two polynomials.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Add,
    Mul,
}

impl Op {
    pub const ALL: [Op; 2] = [Op::Add, Op::Mul];

    pub fn name(self) -> &'static str {
        match self {
            Op::Add => "add",
            Op::Mul => "mul",
        }
    }

    /// The criterion group, apart from `arith`'s groups of the same names.
    pub fn group(self) -> String {
        format!("poly_{}", self.name())
    }

    /// Its discriminant before the bench was cut down, which the seed takes
    /// in, so the crates stay what they were.
    fn seed_part(self) -> u64 {
        match self {
            Op::Add => 0,
            Op::Mul => 2,
        }
    }
}

/// The points: both operations, with both shapes and every width; when
/// quick, 8 and 16 bits and fewer checks.
pub struct Grid {
    pub shapes: [Shape; 2],
    pub bits: &'static [u32],
}

/// The shape of the operands, and how many checks a crate of it has.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape {
    /// How many labels the operands use.
    pub labels: u32,
    /// How many terms with labels an operand has, before like terms merge.
    pub terms: u32,
    /// The highest number of labels in one term.
    pub degree: u32,
    /// Checks per crate.
    pub checks: usize,
}

/// One point of the grid.
#[derive(Clone, Copy, Debug)]
pub struct Point {
    pub op: Op,
    pub labels: u32,
    pub terms: u32,
    pub degree: u32,
    pub bits: u32,
    /// Checks per crate. Not part of the point's id: the per-check figures
    /// divide by it.
    pub checks: usize,
}

impl Point {
    /// The parameters, as criterion's benchmark id and in crate names.
    pub fn param(self) -> String {
        format!(
            "l{}_t{}_d{}_b{}",
            self.labels, self.terms, self.degree, self.bits
        )
    }

    /// The shape, `labels:terms:degree`.
    pub fn shape(self) -> String {
        format!("{}:{}:{}", self.labels, self.terms, self.degree)
    }

    /// A coefficient: 1 to `2^bits`.
    fn coefficient(self, rng: &mut Rng) -> Coef {
        Coef::new(1 + rng.bits(self.bits))
    }

    /// A constant: below `2^bits`.
    fn constant(self, rng: &mut Rng) -> Coef {
        Coef::new(rng.bits(self.bits))
    }
}

impl Grid {
    pub fn points(&self) -> Vec<Point> {
        let mut points = Vec::new();
        for op in Op::ALL {
            for shape in &self.shapes {
                for &bits in self.bits {
                    points.push(Point {
                        op,
                        labels: shape.labels,
                        terms: shape.terms,
                        degree: shape.degree,
                        bits,
                        checks: shape.checks,
                    });
                }
            }
        }
        points
    }
}

pub fn grid() -> &'static Grid {
    static GRID: OnceLock<Grid> = OnceLock::new();
    GRID.get_or_init(|| {
        let shape = |labels, terms, degree, checks| Shape {
            labels,
            terms,
            degree,
            checks,
        };
        if crate::common::grid().quick {
            Grid {
                // Both shapes still, so both lines of the charts show.
                shapes: [shape(2, 2, 1, 20), shape(8, 8, 4, 2)],
                bits: &[8, 16],
            }
        } else {
            Grid {
                shapes: [shape(2, 2, 1, 50), shape(8, 8, 4, 10)],
                bits: &[8, 16, 32, 48, 64],
            }
        }
    })
}

/// The seed of a point, the same for its two crates. It is what it was
/// before the bench was cut down, so the crates are too.
fn seed(p: Point) -> u64 {
    1 << 40
        | u64::from(p.bits) << 32
        | u64::from(p.degree) << 24
        | u64::from(p.terms) << 16
        | u64::from(p.labels) << 8
        | p.op.seed_part()
}

// ---------------------------------------------------------------------------
// Polynomials
// ---------------------------------------------------------------------------

/// A label: its index in the context.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Label(u32);

impl Label {
    fn name(self) -> String {
        format!("L0_{}", self.0)
    }
}

/// A coefficient or a constant, of 256 bits: four 64-bit limbs, lowest
/// first. A product of two polynomials with 64-bit coefficients has
/// coefficients of up to about 141 bits.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Coef([u64; 4]);

impl Coef {
    const ONE: Coef = Coef([1, 0, 0, 0]);

    fn new(n: u128) -> Coef {
        Coef([n as u64, (n >> 64) as u64, 0, 0])
    }

    fn is_zero(self) -> bool {
        self.0 == [0; 4]
    }

    /// The value, when it fits in a `u128`.
    fn to_u128(self) -> Option<u128> {
        (self.0[2] == 0 && self.0[3] == 0)
            .then(|| u128::from(self.0[0]) | u128::from(self.0[1]) << 64)
    }

    /// The base-8 digits, lowest first; none for zero.
    fn octal(self) -> Vec<u8> {
        let bit = |i: usize| (self.0[i / 64] >> (i % 64)) as u8 & 1;
        let top = (0..256).rev().find(|&i| bit(i) == 1).map_or(0, |i| i + 1);
        (0..top)
            .step_by(3)
            .map(|i| {
                (0..3)
                    .filter(|&k| i + k < 256)
                    .map(|k| bit(i + k) << k)
                    .sum()
            })
            .collect()
    }
}

impl std::ops::AddAssign for Coef {
    fn add_assign(&mut self, rhs: Coef) {
        let mut carry = 0u128;
        for i in 0..4 {
            let s = u128::from(self.0[i]) + u128::from(rhs.0[i]) + carry;
            self.0[i] = s as u64;
            carry = s >> 64;
        }
        assert_eq!(carry, 0, "a coefficient needs more than 256 bits");
    }
}

impl std::ops::Mul for Coef {
    type Output = Coef;

    fn mul(self, rhs: Coef) -> Coef {
        let mut out = [0u64; 8];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..4 {
                // At most (2^64 - 1)^2 + 2 (2^64 - 1) = 2^128 - 1: no overflow.
                let t =
                    u128::from(out[i + j]) + u128::from(self.0[i]) * u128::from(rhs.0[j]) + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
            }
            out[i + 4] = carry as u64;
        }
        assert_eq!(out[4..], [0; 4], "a coefficient needs more than 256 bits");
        Coef([out[0], out[1], out[2], out[3]])
    }
}

/// Each term's labels, sorted, with its coefficient; the constant's labels
/// are empty. No coefficient is zero.
type Poly = BTreeMap<Vec<Label>, Coef>;

fn add(a: &Poly, b: &Poly) -> Poly {
    let mut sum = a.clone();
    for (labels, &c) in b {
        *sum.entry(labels.clone()).or_default() += c;
    }
    sum
}

fn mul(a: &Poly, b: &Poly) -> Poly {
    let mut product = Poly::new();
    for (la, &ca) in a {
        for (lb, &cb) in b {
            let mut labels: Vec<Label> = la.iter().chain(lb).copied().collect();
            labels.sort();
            *product.entry(labels).or_default() += ca * cb;
        }
    }
    product
}

/// A term of 1 to `degree` labels, drawn from the point's labels.
fn term(p: Point, rng: &mut Rng) -> Vec<Label> {
    let degree = 1 + rng.below(u128::from(p.degree)) as usize;
    let mut labels: Vec<Label> = (0..degree)
        .map(|_| Label(rng.below(u128::from(p.labels)) as u32))
        .collect();
    labels.sort();
    labels
}

/// `p.terms` terms with labels, their coefficients and a constant of the
/// point's width.
fn operand(p: Point, rng: &mut Rng) -> Poly {
    let mut poly = Poly::new();
    for _ in 0..p.terms {
        *poly.entry(term(p, rng)).or_default() += p.coefficient(rng);
    }
    let c = p.constant(rng);
    if !c.is_zero() {
        poly.insert(Vec::new(), c);
    }
    poly
}

// ---------------------------------------------------------------------------
// Writing them as types
// ---------------------------------------------------------------------------

/// A static number: its alias up to 64, its digits above.
fn number(n: Coef) -> String {
    match n.to_u128() {
        Some(n) if n <= 64 => format!("U{n}"),
        Some(n) => numeral(n),
        // As `numeral` writes it: base 8, lowest digit outermost.
        None => {
            let digits = n.octal();
            let mut s: String = digits.iter().map(|d| format!("D{d}<")).collect();
            s.push('Z');
            s.push_str(&">".repeat(digits.len()));
            s
        }
    }
}

/// `items` combined with `ctor` (`Sum` or `Prod`) as a random binary tree.
pub fn tree(items: &[String], ctor: &str, rng: &mut Rng) -> String {
    if items.len() == 1 {
        return items[0].clone();
    }
    let split = 1 + rng.below(items.len() as u128 - 1) as usize;
    format!(
        "{ctor}<{}, {}>",
        tree(&items[..split], ctor, rng),
        tree(&items[split..], ctor, rng)
    )
}

/// One term as a type: its coefficient and labels as factors, in a random
/// order and grouping.
fn write_term(labels: &[Label], c: Coef, rng: &mut Rng) -> String {
    let mut factors: Vec<String> = labels.iter().map(|l| l.name()).collect();
    if c != Coef::ONE || factors.is_empty() {
        factors.push(number(c));
    }
    rng.shuffle(&mut factors);
    tree(&factors, "Prod", rng)
}

/// A polynomial as a type: its terms in a random order and grouping.
fn write(p: &Poly, rng: &mut Rng) -> String {
    let mut terms: Vec<String> = p.iter().map(|(l, &c)| write_term(l, c, rng)).collect();
    if terms.is_empty() {
        return "U0".into();
    }
    rng.shuffle(&mut terms);
    tree(&terms, "Sum", rng)
}

/// The labels and coefficients a polynomial is written with, for the control.
fn names(p: &Poly) -> Vec<String> {
    p.iter()
        .flat_map(|(labels, &c)| {
            labels
                .iter()
                .map(|l| l.name())
                .chain(std::iter::once(number(c)))
        })
        .collect()
}

/// One check: the expression, what it must work out to, and the plain types
/// the control names instead.
struct Check {
    expr: String,
    expected: String,
    mention: Vec<String>,
}

fn make(p: Point, rng: &mut Rng) -> Check {
    let (a, b) = (operand(p, rng), operand(p, rng));
    let (ctor, result) = match p.op {
        Op::Add => ("Sum", add(&a, &b)),
        Op::Mul => ("Prod", mul(&a, &b)),
    };
    Check {
        expr: format!("{ctor}<{}, {}>", write(&a, rng), write(&b, rng)),
        expected: write(&result, rng),
        mention: [names(&a), names(&b), names(&result)].concat(),
    }
}

/// The mean number of `Sum` and `Prod` nodes in a check of `p`, both sides:
/// the operations the compiler works out per check.
pub fn nodes_per_check(p: Point) -> f64 {
    let mut rng = Rng::new(seed(p));
    let mut total = 0usize;
    for _ in 0..p.checks {
        let c = make(p, &mut rng);
        for side in [&c.expr, &c.expected] {
            total += side.matches("Sum<").count() + side.matches("Prod<").count();
        }
    }
    total as f64 / p.checks.max(1) as f64
}

// ---------------------------------------------------------------------------
// Crates
// ---------------------------------------------------------------------------

/// What every generated crate starts with: the check helpers, the context
/// and its labels.
fn prelude(header: &str, labels: u32) -> String {
    let mut s = format!(
        "//! Generated by entype-bench: {header}.\n\
         #![allow(dead_code, unused_imports)]\n\
         use entype::algebra::*;\n\
         use entype::nat::__private::Dynamic;\n\
         \n\
         /// `A: Same<B>` holds when `A` and `B` are one type.\n\
         pub trait Same<B> {{}}\n\
         impl<T> Same<T> for T {{}}\n\
         fn check<A: Same<B>, B>() {{}}\n\
         fn mention<T>() {{}}\n\
         \n\
         /// The context of the labels: entype's own, as `#[entype]` makes it in a\n\
         /// function with only primitive parameters. The checks only name\n\
         /// types, so its lifetime is `'static`.\n\
         pub type Cx0 = ::entype::scope::__private::Ctx<'static, ::entype::scope::__private::RootKey>;\n"
    );
    for i in 0..labels {
        writeln!(s, "type L0_{i} = Dynamic<Cx0, U{i}>;").unwrap();
    }
    s
}

/// The crate of checks of `p` (`control == false`), or its control.
pub fn source(p: Point, control: bool) -> String {
    let n = p.checks;
    let kind = if control {
        "control, no arithmetic"
    } else {
        "arith"
    };
    let header = format!(
        "poly {} with {} labels, {} terms, degree {}, {}-bit coefficients, {n} checks, {kind}",
        p.op.name(),
        p.labels,
        p.terms,
        p.degree,
        p.bits
    );
    let mut s = prelude(&header, p.labels);
    // The same seed for both crates of a point, so they name the same types.
    let mut rng = Rng::new(seed(p));
    s.push_str("\npub fn checks() {\n");
    for _ in 0..n {
        let c = make(p, &mut rng);
        if control {
            writeln!(s, "    mention::<({},)>();", c.mention.join(", ")).unwrap();
        } else {
            writeln!(s, "    check::<{}, {}>();", c.expr, c.expected).unwrap();
        }
    }
    s.push_str("}\n");
    s
}
