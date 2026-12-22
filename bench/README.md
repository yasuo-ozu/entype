# entype-bench

Benchmarks of what entype's type-level arithmetic costs the compiler, in compile
time and peak memory:

1. **Static numbers against typenum:** `add`, `sub`, `mul`, `min`, `max` and
   `cmp` on numbers of 8 to 48 bits.
2. **Labeled numbers against static numbers:** `add` and `mul` from 8 to 64
   bits, with labeled numbers in two shapes (labels:terms:degree `2:2:1` and
   `8:8:4`).
3. **Generic code:** a generic function with `NatAdd` and `NatMul` bounds,
   and a call of one, with entype built with `alloc` and without any features.

The first two are charts. The crate's README shows eight of them.

## Running

```sh
cd bench
./run.sh                     # about 17 min
ENTYPE_BENCH_QUICK=1 ./run.sh  # under 3 min, with fewer checks
```

- On a CPU with two kinds of cores, run it on the fast cores only, as
  `taskset -c 0-11 ./run.sh` on an i7-1280P. Otherwise the numbers are noisy.
- The results go to `bench/target/`, or to `$CARGO_TARGET_DIR`:
  the CSVs to `criterion/`, and the charts to `plots/`, where `index.html`
  shows them all.
- A full run copies the README's eight charts to `bench/plots/`, which is
  tracked. A quick run leaves them alone.
- `ENTYPE_BENCH_SAMPLES` sets the compiles per crate (10 by default).
- To run one bench, use `cargo bench --bench arith` (or `arith-poly`, or
  `generic`), then `python3 plot.py`.

## How it is measured

Each bench writes crates of checks, such as `check::<Sum<A, B>, C>()`, which
compiles only if `A + B` is `C`. For each, it writes a control crate with the
same types and no arithmetic. rustc compiles each crate with
`--emit=metadata`, as `cargo check` does, and criterion takes the median. One
check costs the crate minus its control, divided by the number of checks. The
entype measured is this checkout, against typenum 1.20.1. Peak memory is
measured on Linux only.

A check on polynomials is `check::<Sum<A, B>, R>()`, where `A`, `B` and `R`
are polynomials written with `Sum` and `Prod` of labels and numbers. Its
control builds `A`, `B` and `R` too, so one check costs one `Sum` or `Prod` of
two built polynomials and its comparison, as one on static numbers does. A
`Sum` is a small part of its crate, so its crates get five times the samples.

The generic bench has 1000 functions or 200 calls in a crate:

| case | one item |
|---|---|
| `natadd` | `fn g<N: NatAdd<M>, M: Nat>() {}` |
| `natadd_natmul` | `fn g<N: NatAdd<M> + NatMul<M>, M: Nat>() {}` |
| `chain` | `fn g<A: NatAdd<B>, B: Nat, C: Nat>() where Sum<A, B>: NatAdd<C> {}` |
| `equation` | `fn g<A: Nat, B: NatAdd<C, Output = A>, C: Nat>() {}` |
| `body` | `fn g<N: NatAdd<M>, M: Nat>(n: N, m: M) -> usize { (n + m).value() }` |
| `call_static` | `need::<A, B>()` on static numbers of 32 bits |
| `call_labeled` | `need::<A, B>()` on two labels |

Here `fn need<A: NatAdd<B>, B: Nat>() {}`. The control of a function has
`Nat` bounds only. One item costs tens to hundreds of µs, which is close to
the noise on a busy machine or in a quick run.
