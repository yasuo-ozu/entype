//! Criterion benchmark: the compile time and peak memory of generic functions
//! with bounds on `NatAdd` and `NatMul`, and of calls of such a function, so
//! that a change to `Nat` or `NatAdd` that makes generic code slower to check
//! shows up here.
//!
//! `cd bench && cargo bench --offline --bench generic`, with the settings of
//! `arith`'s `common`. The cases are in `cases`. Each runs twice: against
//! entype built with `alloc`, as the other benches build it, and against entype
//! built without any features. It writes `entype-generic.csv` to criterion's
//! folder, `target/criterion`.
//!
//! It shares `arith`'s harness: the time is of `rustc --emit=metadata`, as
//! `cargo check` runs it, and the peak memory is measured once per crate, on
//! Linux only.

mod cases;
#[allow(dead_code)] // `arith`'s grid, of which this bench uses the settings
#[path = "../arith/common.rs"]
mod common;
#[path = "../arith/harness.rs"]
mod harness;
mod report;
#[allow(dead_code)] // `arith`'s crates, of which this bench uses the helpers
#[path = "../arith/sources.rs"]
mod sources;

use cases::{Build, Case};
use common::configure_compiles;
use criterion::{BenchmarkId, Criterion};
use harness::Harness;

fn main() {
    let mut c = Criterion::default().without_plots().configure_from_args();
    let mut g = c.benchmark_group(report::GROUP);
    configure_compiles(&mut g);
    // The crates of a case run one after the other, under similar load.
    for case in Case::ALL {
        for build in Build::ALL {
            for control in [true, false] {
                let id = BenchmarkId::new(report::id(case, control), build.name());
                g.bench_function(id, |b| {
                    // Called for the warm-up and every sample; the crate is
                    // written and checked once, outside the timed part.
                    let h = match build {
                        Build::Alloc => Harness::get(),
                        Build::Featureless => Harness::featureless(),
                    };
                    let name = report::crate_name(case, build, control);
                    h.ensure(&name, || cases::source(case, build, control));
                    // The peak memory, once: untimed.
                    h.measure_peak(&name);
                    b.iter_custom(|iters| (0..iters).map(|_| h.compile(&name)).sum());
                });
            }
        }
    }
    g.finish();
    c.final_summary();
    report::write();
}
