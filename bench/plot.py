"""Line charts of the two benches: entype against typenum on static numbers, and
polynomials against static numbers.

Reads entype-arith.csv (from `cargo bench --bench arith`) and entype-arith-poly.csv
(from `cargo bench --bench arith-poly`) in criterion's folder, and writes
index.html, one page with every chart, and each chart as its own .svg file.
If entype-generic.csv (from `cargo bench --bench generic`) is there too,
index.html also shows it, as a table: its cases are not points on a line.
Python's standard library only.

usage: python3 plot.py [criterion-dir] [out-dir]
       (defaults: criterion and plots in $CARGO_TARGET_DIR if it is set, as
       the benches write there, else in the workspace's target)
"""
import csv, html, math, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.environ.get("CARGO_TARGET_DIR") or os.path.join(HERE, "..", "target")
SRC = sys.argv[1] if len(sys.argv) > 1 else os.path.join(TARGET, "criterion")
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.join(TARGET, "plots")
esc = html.escape
NAN = math.nan

# ---------------------------------------------------------------- data


def rows(name):
    path = os.path.join(SRC, name)
    if not os.path.exists(path):
        sys.exit(f"{path} is missing: run the bench that writes it first (see README.md)")
    return list(csv.DictReader(open(path)))


def num(s):
    return float(s) if s not in (None, "") else NAN


static = {(r["op"], int(r["bits"])): r for r in rows("entype-arith.csv")}
poly = {(r["op"], r["shape"], int(r["bits"])): num(r["us_per_node"]) for r in rows("entype-arith-poly.csv")}


# The generic bench: optional, so the charts can be drawn without it.
GENERIC_CSV = os.path.join(SRC, "entype-generic.csv")
generic = list(csv.DictReader(open(GENERIC_CSV))) if os.path.exists(GENERIC_CSV) else []


def sval(op, bits, col):
    r = static.get((op, bits))
    return num(r[col]) if r else NAN


OPS = [("add", "add · Sum<A, B>"), ("sub", "sub · Diff<A, B>"), ("mul", "mul · Prod<A, B>"),
       ("min", "min · Min<A, B>"), ("max", "max · Max<A, B>"), ("cmp", "cmp · Compare<A, B>")]
# The widths every operation on static numbers has (add and mul have 64 too,
# for the polynomial charts).
STATIC_BITS = sorted(set.intersection(*[{b for (o, b) in static if o == op} for op, _ in OPS]
                                      if all(any(o == op for o, _ in static) for op, _ in OPS)
                                      else [{b for _, b in static}]))
POLY_BITS = sorted({b for (_, _, b) in poly})
SHAPES = [("2:2:1", "polynomials 2:2:1, per node", "6 4"), ("8:8:4", "polynomials 8:8:4, per node", "1.5 3.5")]

# ---------------------------------------------------------------- charts


def small_line(title, xs, series, unit, fmt="{:,.1f}", W=250, H=190):
    """series: (name, css var, [y]). Linear y from 0; a NaN leaves a gap."""
    L, R, T, B = 46, 14, 16, 28
    vals = [v for _, _, ys in series for v in ys if not math.isnan(v)]
    if not vals:
        return None
    ymin, ymax = min(0.0, min(vals) * 1.1), max(vals) * 1.1 or 1.0
    span = ymax - ymin
    step = 10 ** math.floor(math.log10(span / 4))
    for m in (1, 2, 2.5, 5, 10):
        if span / (step * m) <= 5:
            step *= m
            break
    ymin = math.floor(ymin / step) * step
    lo, hi = min(xs), max(xs)
    xp = lambda x: L + (x - lo) * (W - L - R) / ((hi - lo) or 1)
    yp = lambda v: T + (1 - (v - ymin) / (ymax - ymin)) * (H - T - B)
    out = [f'<svg viewBox="0 0 {W} {H}" width="{W}" role="img" aria-label="{esc(title)}">']
    t = ymin
    while t <= ymax + step / 1000:
        t = round(t / step) * step
        out.append(f'<line class="{"base" if t == 0 else "grid"}" x1="{L}" x2="{W - R}" y1="{yp(t):.1f}" y2="{yp(t):.1f}"/>')
        lab = f"{t / 1000:g}k" if abs(t) >= 1000 else f"{t:g}"
        out.append(f'<text class="tick" x="{L - 6}" y="{yp(t) + 4:.1f}" text-anchor="end">{lab}</text>')
        t += step
    for x in xs:
        out.append(f'<text class="tick" x="{xp(x):.1f}" y="{H - 8}" text-anchor="middle">{x}</text>')
    for name, var, ys in series:
        runs, cur = [], []
        for x, v in zip(xs, ys):
            if math.isnan(v):
                runs, cur = runs + ([cur] if cur else []), []
            else:
                cur.append(f"{xp(x):.1f},{yp(v):.1f}")
        runs += [cur] if cur else []
        for run in runs:
            out.append(f'<polyline points="{" ".join(run)}" fill="none" stroke="var({var})" stroke-width="2" '
                       f'stroke-linejoin="round" stroke-linecap="round"/>')
        for x, v in zip(xs, ys):
            if not math.isnan(v):
                out.append(f'<g class="hit"><circle cx="{xp(x):.1f}" cy="{yp(v):.1f}" r="9" fill="transparent"/>'
                           f'<circle cx="{xp(x):.1f}" cy="{yp(v):.1f}" r="4" fill="var({var})" '
                           f'stroke="var(--surface-1)" stroke-width="2"/>'
                           f"<title>{esc(title)} · {x} bits · {esc(name)}: {fmt.format(v)} {esc(unit)}</title></g>")
    out.append("</svg>")
    return title, W, H, "".join(out)


def log_line(title, xs, series, unit, W=640, H=400):
    """series: (name, css var, [y], dash or None). Log y; a NaN leaves a gap.
    Dashed series get hollow markers."""
    L, R, T, B = 56, 12, 14, 28
    vals = [v for _, _, ys, _ in series for v in ys if not math.isnan(v) and v > 0]
    if not vals:
        return None
    lo, hi = 10 ** math.floor(math.log10(min(vals))), 10 ** math.ceil(math.log10(max(vals)))
    if lo == hi:
        hi *= 10
    xp = lambda x: L + 8 + (x - xs[0]) * (W - L - R - 16) / ((xs[-1] - xs[0]) or 1)
    yp = lambda v: T + (1 - (math.log10(v) - math.log10(lo)) / (math.log10(hi) - math.log10(lo))) * (H - T - B)
    out = [f'<svg viewBox="0 0 {W} {H + 12}" width="{W}" role="img" aria-label="{esc(title)}">']
    for e in range(int(math.log10(lo)), int(math.log10(hi)) + 1):
        for m in (1, 3):
            t = m * 10 ** e
            if lo <= t <= hi:
                lab = f"{t / 1000:g} ms" if t >= 1000 else f"{t:g} µs"
                out.append(f'<line class="grid" x1="{L}" x2="{W - R}" y1="{yp(t):.1f}" y2="{yp(t):.1f}"/>'
                           f'<text class="tick" x="{L - 6}" y="{yp(t) + 4:.1f}" text-anchor="end">{lab}</text>')
    out.append(f'<line class="base" x1="{L}" x2="{W - R}" y1="{H - B}" y2="{H - B}"/>')
    for x in xs:
        out.append(f'<text class="tick" x="{xp(x):.1f}" y="{H - 10}" text-anchor="middle">{x}</text>')
    for name, var, ys, dashed in series:
        pts = [(xp(x), yp(v)) for x, v in zip(xs, ys) if not math.isnan(v) and v > 0]
        dash = f' stroke-dasharray="{dashed}"' if dashed else ""
        if len(pts) > 1:
            out.append(f'<polyline points="{" ".join(f"{a:.1f},{b:.1f}" for a, b in pts)}" fill="none" '
                       f'stroke="var({var})" stroke-width="2"{dash} stroke-linejoin="round" stroke-linecap="round"/>')
        for x, v in zip(xs, ys):
            if not math.isnan(v) and v > 0:
                fill, stroke = ("var(--surface-1)", f"var({var})") if dashed else (f"var({var})", "var(--surface-1)")
                out.append(f'<g class="hit"><circle cx="{xp(x):.1f}" cy="{yp(v):.1f}" r="9" fill="transparent"/>'
                           f'<circle cx="{xp(x):.1f}" cy="{yp(v):.1f}" r="3.5" fill="{fill}" stroke="{stroke}" '
                           f'stroke-width="1.5"/><title>{esc(title)} · {x} bits · {esc(name)}: {v:,.1f} {unit}</title></g>')
    out.append(f'<text class="tick" x="{(L + W - R) / 2:.1f}" y="{H + 6}" text-anchor="middle">'
               f'bits per static number, or per coefficient</text></svg>')
    return title, W, H + 12, "".join(out)


# ---------------------------------------------------------------- the two sections

ENTYPE, TYPENUM = ("entype", "--series-1"), ("typenum", "--muted")

static_time, static_mem = [], []
for op, title in OPS:
    for metric, col, unit, out in (("µs per check", "us_per_check", "µs", static_time),
                                   ("KiB per check", "kib_per_check", "KiB", static_mem)):
        series = [(name, var, [sval(op, b, (pre + col)) for b in STATIC_BITS])
                  for (name, var), pre in ((ENTYPE, ""), (TYPENUM, "typenum_"))]
        out.append((f"static-{op}-{col.split('_')[0]}", small_line(f"{title} · {metric}", STATIC_BITS, series, unit)))

poly_charts = []
for op in ("add", "mul"):
    series = [("typenum, static numbers", TYPENUM[1], [sval(op, b, "typenum_us_per_check") for b in POLY_BITS], None),
              ("entype, static numbers, per check", ENTYPE[1], [sval(op, b, "us_per_check") for b in POLY_BITS], None)]
    for shape, label, dash in SHAPES:
        series.append((f"entype, {label}", ENTYPE[1], [poly.get((op, shape, b), NAN) for b in POLY_BITS], dash))
    poly_charts.append((f"poly-{op}", log_line(f"{op} · static numbers and polynomials, µs", POLY_BITS, series, "µs")))


# What each case of the generic bench measures, per item.
GENERIC_CASES = {
    "natadd": "fn g<N: NatAdd<M>, M: Nat>()",
    "natadd_natmul": "fn g<N: NatAdd<M> + NatMul<M>, M: Nat>()",
    "chain": "fn g<A: NatAdd<B>, B: Nat, C: Nat>() where Sum<A, B>: NatAdd<C>",
    "equation": "fn g<A: Nat, B: NatAdd<C, Output = A>, C: Nat>()",
    "body": "fn g<N: NatAdd<M>, M: Nat>(n: N, m: M) -> usize { (n + m).value() }",
    "call_static": "need::<A, B>(), static numbers of 32 bits",
    "call_labeled": "need::<A, B>(), two labels",
}


def generic_table():
    """The generic bench as a table: a row per case, the cost of one item
    with entype built with alloc and without features."""
    if not generic:
        return ""
    by = {(r["case"], r["alloc"]): r for r in generic}

    def cell(case, alloc, col):
        r = by.get((case, alloc))
        v = num(r[col]) if r else NAN
        return "" if math.isnan(v) else f"{v:,.1f}"

    rows = "".join(
        f"<tr><td><code>{esc(case)}</code></td><td><code>{esc(GENERIC_CASES.get(case, ''))}</code></td>"
        + "".join(f"<td>{cell(case, alloc, col)}</td>" for col in ("us_per_item", "kib_per_item") for alloc in ("yes", "no"))
        + "</tr>"
        for case in dict.fromkeys(r["case"] for r in generic))
    return f"""<h2>Generic functions and their calls</h2>
<p class="lede">The cost of one generic function with bounds on <code>NatAdd</code> and <code>NatMul</code>, or of one
call of <code>fn need&lt;A: NatAdd&lt;B&gt;, B: Nat&gt;()</code>: a crate of functions or calls (1000 functions or
200 calls in a full run), minus a crate with only <code>Nat</code> bounds or with no bounds, divided by the number of
items. entype is built with <code>alloc</code>, and without any features.</p>
<div class="panel"><table><tr><th>case</th><th>item</th><th>µs, alloc</th><th>µs, no features</th>
<th>KiB, alloc</th><th>KiB, no features</th></tr>{rows}</table></div>
"""


def dot_legend(items):
    return '<div class="legend">' + "".join(
        f'<span class="key"><i style="background:var({v})"></i>{esc(n)}</span>' for n, v in items) + "</div>"


def dash_legend(items):
    return '<div class="legend">' + "".join(
        f'<span class="key"><svg width="30" height="12" aria-hidden="true"><line x1="1" x2="29" y1="6" y2="6" '
        f'stroke="var(--text-secondary)" stroke-width="2"' + (f' stroke-dasharray="{d}"' if d else "")
        + f'/></svg>{esc(n)}</span>' for n, d in items) + "</div>"


def panel(chart, small=True):
    if not chart:
        return ""
    title, _, _, svg = chart
    return f'<figure class="panel{" small" if small else ""}"><figcaption>{esc(title)}</figcaption>{svg}</figure>'


CSS = """
:root{color-scheme:light;--page:#f9f9f7;--surface-1:#fcfcfb;--text-primary:#0b0b0b;--text-secondary:#52514e;
--muted:#898781;--grid:#e1e0d9;--base:#c3c2b7;--border:rgba(11,11,11,.10);--series-1:#2a78d6}
@media (prefers-color-scheme:dark){:root{color-scheme:dark;--page:#0d0d0d;--surface-1:#1a1a19;--text-primary:#f0efec;
--text-secondary:#c3c2b7;--muted:#898781;--grid:#2c2c2a;--base:#383835;--border:rgba(255,255,255,.10);--series-1:#3987e5}}
"""
PAGE_CSS = CSS + """
*{box-sizing:border-box}
body{margin:0;background:var(--page);color:var(--text-primary);font:15px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif}
main{max-width:1180px;margin:0 auto;padding:32px 16px 64px}
h1{font-size:26px;margin:0 0 4px}h2{font-size:19px;margin:44px 0 6px}
p.lede{color:var(--text-secondary);margin:4px 0 14px;max-width:820px}
.row{display:flex;flex-wrap:wrap;gap:14px;align-items:flex-start}
.panel{background:var(--surface-1);border:1px solid var(--border);border-radius:10px;margin:0;padding:12px 12px 6px;max-width:100%;overflow-x:auto}
.panel.small{padding:10px 8px 2px}
figcaption{font-weight:600;font-size:14px;margin:0 4px 6px}
svg{display:block;max-width:100%;height:auto;font:12px system-ui,-apple-system,"Segoe UI",sans-serif}
svg .grid{stroke:var(--grid);stroke-width:1}svg .base{stroke:var(--base);stroke-width:1.5}
svg .tick{fill:var(--muted);font-variant-numeric:tabular-nums}
.hit:hover circle:last-of-type{stroke-width:3}
.legend{display:flex;flex-wrap:wrap;gap:16px;margin:0 4px 6px;font-size:13px;color:var(--text-secondary)}
.key{display:inline-flex;align-items:center;gap:6px}.key i{width:10px;height:10px;border-radius:50%;display:inline-block}
table{border-collapse:collapse;font-size:13px;font-variant-numeric:tabular-nums}
th,td{padding:4px 10px;text-align:right;border-bottom:1px solid var(--grid)}
th:nth-child(-n+2),td:nth-child(-n+2){text-align:left}th{color:var(--text-secondary);font-weight:600}
"""

body = f"""<h1>entype: compile cost of type-level arithmetic</h1>
<h2>Static arithmetic against typenum</h2>
<p class="lede">The same arithmetic on static numbers of each width, in entype and in typenum: the time and the peak
memory of the compiler for one check, such as <code>Sum&lt;A, B&gt;</code> worked out and compared with its result.
Each figure is a crate of checks minus a crate that names the same types without arithmetic, divided by the
number of checks.</p>
{dot_legend([ENTYPE, TYPENUM])}<div class="row">{"".join(panel(c) for _, c in static_time)}</div>
<div class="row" style="margin-top:14px">{"".join(panel(c) for _, c in static_mem)}</div>
<h2>Polynomials against static numbers</h2>
<p class="lede">Static numbers: µs per check of one <code>Sum</code> or <code>Prod</code> of two numbers of that many
bits. Polynomials: µs per <code>Sum</code> or <code>Prod</code> node of a check on polynomials in labels, with
coefficients of that many bits, in two shapes (labels:terms:degree). One log-scale chart per operation: colour is
the library, line style the kind of arithmetic.</p>
{dot_legend([("entype", ENTYPE[1]), ("typenum (static numbers only)", TYPENUM[1])])}
{dash_legend([("static numbers, per check", None)] + [(label, dash) for _, label, dash in SHAPES])}
{"".join(f'<div class="row" style="margin-top:14px">{panel(c, small=False)}</div>' for _, c in poly_charts)}
{generic_table()}"""

os.makedirs(OUT, exist_ok=True)
with open(os.path.join(OUT, "index.html"), "w") as f:
    f.write(f'<!doctype html><html lang="en"><head><meta charset="utf-8">'
            f'<meta name="viewport" content="width=device-width,initial-scale=1"><title>entype benchmarks</title>'
            f'<style>{PAGE_CSS}</style></head><body><main>{body}</main></body></html>')

# Each chart on its own: the chart under its title and its key, with the
# colours inline, so that it reads alone, as in the README.
SVG_CSS = CSS + (".grid{stroke:var(--grid);stroke-width:1}.base{stroke:var(--base);stroke-width:1.5}"
                 ".tick{fill:var(--muted)}.title{fill:var(--text-primary);font-weight:600;font-size:14px}"
                 ".key{fill:var(--text-secondary)}text{font:12px system-ui,-apple-system,'Segoe UI',sans-serif}")
STATIC_KEY = [("entype", ENTYPE[1], None), ("typenum", TYPENUM[1], None)]
POLY_KEY = ([("typenum, static numbers", TYPENUM[1], None), ("entype, static numbers", ENTYPE[1], None)]
            + [(f"entype, {label}", ENTYPE[1], dash) for _, label, dash in SHAPES])


def svg_key(items, w, top):
    """The key as SVG, from y = top: a line sample and a name per series, in
    rows that fit the width `w`. Returns the elements and the height."""
    out, x, y = [], 8, top + 12
    for name, var, dash in items:
        width = 24 + 6 + 7 * len(name)  # sample, gap, about 7 px a character
        if x > 8 and x + width > w - 8:
            x, y = 8, y + 16
        d = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<line x1="{x}" x2="{x + 24}" y1="{y - 4}" y2="{y - 4}" stroke="var({var})" stroke-width="2"{d}/>'
                   f'<text class="key" x="{x + 30}" y="{y}">{esc(name)}</text>')
        x += width + 14
    return "".join(out), y - top + 6


written = 0
for name, chart in static_time + static_mem + poly_charts:
    if not chart:
        continue
    title, w, h, svg = chart
    key, kh = svg_key(POLY_KEY if name.startswith("poly-") else STATIC_KEY, w, 26)
    top = 26 + kh
    # The chart's own height: without it, a nested svg fills the outer one's
    # and centres the chart in it, which cuts off the bottom.
    svg = svg.replace(f'width="{w}"', f'width="{w}" height="{h}"', 1)
    with open(os.path.join(OUT, f"{name}.svg"), "w") as f:
        f.write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h + top}" width="{w}" height="{h + top}">'
                f'<style>{SVG_CSS}</style><rect width="100%" height="100%" fill="var(--surface-1)"/>'
                f'<text class="title" x="8" y="18">{esc(title)}</text>{key}'
                f'<g transform="translate(0,{top})">{svg}</g></svg>')
    written += 1
print(f"{os.path.join(OUT, 'index.html')} and {written} .svg files")
