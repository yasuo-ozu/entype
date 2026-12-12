//! What the two benches share: their two settings, the points of `arith`,
//! and reading criterion's estimates.
//!
//! - `ENTYPE_BENCH_SAMPLES`: compiles per measured crate, 10 by default.
//! - `ENTYPE_BENCH_QUICK=1`: a short run to try things out: fewer widths and
//!   checks (each bench says which).
//!
//! The entype measured is the checkout this folder is in.

use crate::sources::Op;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::SystemTime;

/// What to run, from the two settings.
pub struct Grid {
    pub quick: bool,
    /// Checks per generated crate of `arith`: 200, or 100 when quick.
    pub checks: usize,
    pub samples: usize,
}

/// One point of `arith`: an operation on static numbers of `bits` bits.
#[derive(Clone, Copy, Debug)]
pub struct Point {
    pub op: Op,
    pub bits: u32,
}

impl Grid {
    /// Every operation at every width its charts show: 8 to 48 bits, and 64
    /// too for `add` and `mul`, which the charts of polynomials also draw;
    /// 8 and 16 bits when quick.
    pub fn points(&self) -> Vec<Point> {
        Op::ALL
            .iter()
            .flat_map(|&op| {
                let bits: &[u32] = if self.quick { &[8, 16] } else { op.bits() };
                bits.iter().map(move |&bits| Point { op, bits })
            })
            .collect()
    }
}

pub fn grid() -> &'static Grid {
    static GRID: OnceLock<Grid> = OnceLock::new();
    GRID.get_or_init(|| {
        let quick = env::var("ENTYPE_BENCH_QUICK").is_ok_and(|v| v == "1");
        let samples = env::var("ENTYPE_BENCH_SAMPLES").map_or(10, |v| {
            v.trim()
                .parse()
                .ok()
                .filter(|&n| n >= 10)
                .unwrap_or_else(|| {
                    panic!("ENTYPE_BENCH_SAMPLES: give a number of 10 or more, not {v:?}")
                })
        });
        Grid {
            quick,
            checks: if quick { 100 } else { 200 },
            samples,
        }
    })
}

/// The entype checkout: the folder this bench is in.
pub fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

pub fn target_dir() -> PathBuf {
    env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("target"))
}

/// Where criterion writes its estimates, and the benches their CSVs.
pub fn criterion_dir() -> PathBuf {
    target_dir().join("criterion")
}

/// The median of criterion's estimate in the directory `dir`, in ms, if it
/// was written at `since` or later.
pub fn median_ms(dir: &Path, since: SystemTime) -> Option<f64> {
    let file = dir.join("new/estimates.json");
    if fs::metadata(&file).ok()?.modified().ok()? < since {
        return None;
    }
    let v: serde_json::Value = serde_json::from_str(&fs::read_to_string(file).ok()?).ok()?;
    Some(v["median"]["point_estimate"].as_f64()? * 1e-6)
}

/// Samples of one compile each: flat sampling with the shortest warm-up and
/// target time, so criterion runs one warm-up compile and then exactly one
/// compile per sample.
pub fn configure_compiles(g: &mut criterion::BenchmarkGroup<criterion::measurement::WallTime>) {
    g.sample_size(grid().samples)
        .sampling_mode(criterion::SamplingMode::Flat)
        .warm_up_time(std::time::Duration::from_millis(1))
        .measurement_time(std::time::Duration::from_millis(1));
}

/// The added time of one check, in µs: the crate of checks minus its control
/// (both in ms), over the number of checks.
pub fn per_check(checks: Option<f64>, control: Option<f64>, n: usize) -> Option<f64> {
    Some((checks? - control?) * 1000.0 / n as f64)
}

/// The added peak memory of one check, in KiB: the crate of checks minus its
/// control, over the number of checks.
pub fn kib_per_check(checks: Option<u64>, control: Option<u64>, n: usize) -> Option<f64> {
    Some((checks? as f64 - control? as f64) / n as f64)
}

/// A number for the CSV: two decimals, or empty.
pub fn cell(v: Option<f64>) -> String {
    v.map_or(String::new(), |v| format!("{v:.2}"))
}
