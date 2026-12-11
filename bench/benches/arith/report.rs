//! `entype-arith.csv`: per operation and width, the cost of one check in entype
//! and in typenum, in µs of compile time and KiB of the compiler's peak
//! memory. One check's cost is the crate of checks minus its control, over
//! the number of checks. Only estimates and measurements written during this
//! run are used, so a filtered run writes only what it ran.

use crate::common::{cell, grid, kib_per_check, median_ms, per_check};
use crate::harness::Harness;
use crate::sources::Lib;
use std::fmt::Write;
use std::fs;

/// The benchmark name of a crate within its operation's group.
pub fn id(lib: Lib, control: bool) -> &'static str {
    match (lib, control) {
        (Lib::Entype, false) => "arith",
        (Lib::Entype, true) => "control",
        (Lib::Typenum, false) => "typenum",
        (Lib::Typenum, true) => "typenum_control",
    }
}

/// The generated crate of one point, library and kind.
pub fn crate_name(p: crate::common::Point, lib: Lib, control: bool) -> String {
    format!("{}_{}_{}", p.op.name(), p.bits, id(lib, control))
}

pub fn write(h: &Harness) {
    let n = grid().checks;
    let mut csv = String::from(
        "op,bits,us_per_check,kib_per_check,typenum_us_per_check,typenum_kib_per_check\n",
    );
    let mut any = false;
    for p in grid().points() {
        let mut line = format!("{},{}", p.op.name(), p.bits);
        for lib in [Lib::Entype, Lib::Typenum] {
            let time = [false, true].map(|control| {
                let dir = h
                    .criterion
                    .join(p.op.name())
                    .join(id(lib, control))
                    .join(p.bits.to_string());
                median_ms(&dir, h.started)
            });
            let kib = [false, true].map(|control| h.peak(&crate_name(p, lib, control)));
            any |= time.iter().any(Option::is_some);
            let us = per_check(time[0], time[1], n);
            write!(
                line,
                ",{},{}",
                cell(us),
                cell(kib_per_check(kib[0], kib[1], n))
            )
            .unwrap();
        }
        writeln!(csv, "{line}").unwrap();
    }
    if !any {
        // `--test`, or a filter that matched nothing: keep the last CSV.
        println!("No estimates from this run, so the last CSV is kept.");
        return;
    }
    fs::create_dir_all(&h.criterion).unwrap();
    let path = h.criterion.join("entype-arith.csv");
    fs::write(&path, csv).unwrap();
    println!("written: {}", path.display());
}
