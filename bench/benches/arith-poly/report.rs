//! `entype-arith-poly.csv`: per operation, shape and width, the compile time of
//! one `Sum` or `Prod` node of a check, in µs: the crate of checks minus its
//! control, over the number of checks, over the nodes of a check. Only
//! estimates written during this run are used, so a filtered run writes only
//! what it ran.

use crate::common::{cell, median_ms, per_check};
use crate::harness::Harness;
use crate::poly::{Point, grid, nodes_per_check};
use std::fmt::Write;
use std::fs;

/// The benchmark name of a crate within its operation's group.
pub fn id(control: bool) -> &'static str {
    if control { "control" } else { "arith" }
}

/// The generated crate of one point and kind.
pub fn crate_name(p: Point, control: bool) -> String {
    format!("poly_{}_{}_{}", p.op.name(), p.param(), id(control))
}

pub fn write(h: &Harness) {
    let mut csv = String::from("op,shape,bits,us_per_node\n");
    let mut any = false;
    for p in grid().points() {
        let [checks, control] = [false, true].map(|c| {
            let dir = h.criterion.join(p.op.group()).join(id(c)).join(p.param());
            median_ms(&dir, h.started)
        });
        any |= checks.is_some() || control.is_some();
        let per_node = per_check(checks, control, p.checks).map(|us| us / nodes_per_check(p));
        writeln!(
            csv,
            "{},{},{},{}",
            p.op.name(),
            p.shape(),
            p.bits,
            cell(per_node)
        )
        .unwrap();
    }
    if !any {
        println!("No estimates from this run, so the last CSV is kept.");
        return;
    }
    fs::create_dir_all(&h.criterion).unwrap();
    let path = h.criterion.join("entype-arith-poly.csv");
    fs::write(&path, csv).unwrap();
    println!("written: {}", path.display());
}
