//! Criterion benchmark: the compile time of type-level arithmetic on static
//! numbers, entype against typenum, and the peak memory of the compiler while
//! it works it out.
//!
//! `cd bench && cargo bench --offline --bench arith`, with the settings in
//! `common`. It writes `entype-arith.csv` to criterion's folder,
//! `target/criterion`, which `plot.py` reads.
//!
//! Both are of `rustc --emit=metadata`, as `cargo check` runs it. The peak
//! memory is measured once per crate, in one more compile outside the timed
//! samples, on Linux only (see `harness`).

mod common;
mod harness;
mod report;
mod sources;

use common::{Point, configure_compiles, grid};
use criterion::{BenchmarkId, Criterion};
use harness::Harness;
use sources::{Lib, Op};

fn main() {
    let mut c = Criterion::default().without_plots().configure_from_args();
    let grid = grid();
    // One group per operation. The crates of a point run one after the
    // other, under similar load.
    for op in Op::ALL {
        let mut g = c.benchmark_group(op.name());
        configure_compiles(&mut g);
        for p in grid.points().into_iter().filter(|p| p.op == op) {
            for lib in [Lib::Entype, Lib::Typenum] {
                for control in [true, false] {
                    let id = BenchmarkId::new(report::id(lib, control), p.bits);
                    g.bench_with_input(id, &p, |b, &p: &Point| {
                        // Called for the warm-up and every sample; the crate
                        // is written and checked once, outside the timed part.
                        let h = Harness::get();
                        let name = report::crate_name(p, lib, control);
                        h.ensure(&name, || sources::source(p, grid.checks, control, lib));
                        // The peak memory, once: untimed, and no compile after
                        // the first call.
                        h.measure_peak(&name);
                        b.iter_custom(|iters| (0..iters).map(|_| h.compile(&name)).sum());
                    });
                }
            }
        }
        g.finish();
    }
    c.final_summary();
    if let Some(h) = Harness::try_get() {
        report::write(h);
    }
}
