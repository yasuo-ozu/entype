//! Criterion benchmark: the compile time of sums and products of polynomials
//! in labels, `Poly` numbers: one `Sum` or `Prod` of two built polynomials.
//!
//! `cd bench && cargo bench --offline --bench arith-poly`, with the settings
//! of `arith`'s `common`. The points are `add` and `mul`, with two shapes of
//! the operands and coefficients of 8 to 64 bits; `poly` describes them. It
//! writes `entype-arith-poly.csv` to criterion's folder, `target/criterion`,
//! which `plot.py` reads.
//!
//! It shares `arith`'s harness: the time is of `rustc --emit=metadata`, as
//! `cargo check` runs it.

#[allow(dead_code)] // `arith`'s grid, of which this bench uses the settings
#[path = "../arith/common.rs"]
mod common;
#[allow(dead_code)] // `arith`'s; the peak memory is not used here
#[path = "../arith/harness.rs"]
mod harness;
mod poly;
mod report;
#[allow(dead_code)] // `arith`'s crates, of which this bench uses the helpers
#[path = "../arith/sources.rs"]
mod sources;

use common::configure_compiles;
use criterion::{BenchmarkId, Criterion};
use harness::Harness;
use poly::{Op, Point, grid};

fn main() {
    let mut c = Criterion::default().without_plots().configure_from_args();
    for op in Op::ALL {
        let mut g = c.benchmark_group(op.group());
        configure_compiles(&mut g);
        if op == Op::Add {
            // A sum is a small part of its crate, next to building the
            // operands, so it needs more samples to rise above the noise.
            g.sample_size(5 * common::grid().samples);
        }
        for p in grid().points().into_iter().filter(|p| p.op == op) {
            for control in [true, false] {
                let id = BenchmarkId::new(report::id(control), p.param());
                g.bench_with_input(id, &p, |b, &p: &Point| {
                    // Called for the warm-up and every sample; the crate is
                    // written and checked once, outside the timed part.
                    let h = Harness::get();
                    let name = report::crate_name(p, control);
                    h.ensure(&name, || poly::source(p, control));
                    b.iter_custom(|iters| (0..iters).map(|_| h.compile(&name)).sum());
                });
            }
        }
        g.finish();
    }
    c.final_summary();
    if let Some(h) = Harness::try_get() {
        report::write(h);
    }
}
