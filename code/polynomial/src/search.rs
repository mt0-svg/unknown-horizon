// A certificate with a given P and room to spare: maximise t under Q_A >= t, E >= t/4, B >= t at points of D (linear program in floating point), then round the
// coefficients, in the variables Y = (n/R) (y - mean y), to multiples of 2^-S. The exact checks are those of check.rs and trees.rs. Rows and power sums: lpbase.rs.
// Usage: search N DEG RN/RD GRID PN/PD S OUTFILE [CUTS]
mod lpbase;
use lpbase::*;
use std::io::Write;
fn frac(s: &str) -> (i64, i64) {
    let mut w = s.split('/').map(|t| t.parse::<i64>().unwrap());
    (w.next().unwrap(), w.next().unwrap_or(1))
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n: usize = a[1].parse().unwrap();
    let d: usize = a[2].parse().unwrap();
    let (rn, rd) = frac(&a[3]);
    let r = rn as f64 / rd as f64;
    let m: usize = a[4].parse().unwrap();
    let (pn, pd) = frac(&a[5]);
    let p = pn as f64 / pd as f64;
    let s: i32 = a[6].parse().unwrap();
    let b = Basis::new(n, d);
    let nb = b.ex.len();
    // last unknown: -t, minimised
    let turn = |rw: Vec<(Vec<f64>, f64)>, edge: bool| -> Vec<(Vec<f64>, f64)> {
        let k = rw.len() - if edge { 2 } else { 1 };
        rw.into_iter()
            .enumerate()
            .map(|(i, (mut v, c))| {
                if i == k {
                    v[nb] = 0.25;
                    (v, c - p)
                } else {
                    v[nb] = 1.0;
                    (v, c)
                }
            })
            .collect()
    };
    let mut cons = vec![];
    for y in grid(n, m, r) {
        let e = y[n - 1] >= r * (1.0 - 1e-12);
        cons.extend(turn(rows(&b, &y, r, 0.0, 0.0), e));
    }
    if let Some(t) = a.get(8).and_then(|f| std::fs::read_to_string(f).ok()) {
        for l in t.lines() {
            let y: Vec<f64> = l.split_whitespace().map(|t| t.parse().unwrap()).collect();
            let e = y[n - 1] >= r * (1.0 - 1e-9);
            cons.extend(turn(rows(&b, &y, if e { y[n - 1] } else { 1e9 }, 0.0, 0.0), e));
        }
    }
    let (x, st) = solve(nb + 1, &cons);
    println!("n = {n} degree {d} ({nb} coefficients) R = {rn}/{rd} grid {m} ({} rows) P = {pn}/{pd}: {st}, margin t = {:.6}, coefficients in units of 2^-{s}", cons.len(), -x[nb]);
    let mut f = std::fs::File::create(&a[7]).unwrap();
    writeln!(f, "{n} {d} {rn} {rd} {pn} {pd} {s} 1").unwrap();
    for i in 0..nb {
        writeln!(
            f,
            "{} {}",
            b.ex[i].iter().map(|t| t.to_string()).collect::<Vec<_>>().join(" "),
            (x[i] * (r / n as f64).powi(b.deg[i] as i32) * 2f64.powi(s)).round() as i128
        )
        .unwrap();
    }
}
