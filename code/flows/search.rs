// Builds an integer flow certificate for k experts over the clocks W0..4 W0 (paper, Section 13.2). The search is in floating
// point; what is written is only integers. The Lean check decides.
// Usage: search k W0 m lo hi BITS TAU OUTFILE: starting mass about 2^BITS; a node is used when mass * (margin + delta) > TAU, delta being set so that the mass
// is reproduced in one period. Prints the critical constant of the window, the ratio and the number of moves.
// Format of OUTFILE: "k W0", "start n" and n lines "s1 .. sk y" (mass y at the clock W0), then for each clock w = W0 .. 4 W0 - 1 "clock w n" and n lines
// "s1 .. sk A B j": mass 2j leaves s, j goes to s + 1_A and j to s + 1_B, A and B sets of positions (bit i: position i, from the largest coordinate),
// B being the complement of A up to exchanges of equal coordinates, chosen so that both children are sorted.
use std::collections::HashMap;
use std::io::Write;
const OUT: u32 = u32::MAX;
struct G {
    k: usize,
    n: usize,
    ns: usize,
    h: Vec<f64>,
    next: Vec<u32>,
    half: Vec<u32>,
    dbl: Vec<u32>,
    w0: usize,
    st: Vec<Vec<i32>>,
}
fn norm(mut t: Vec<i32>) -> Vec<i32> {
    t.sort_by(|a, b| b.cmp(a));
    let l = *t.last().unwrap();
    for x in t.iter_mut() {
        *x -= l;
    }
    t
}
fn graph(k: usize, w0: usize, m: i32) -> G {
    let mut st: Vec<Vec<i32>> = vec![vec![]];
    for i in 0..k - 1 {
        let mut nx = vec![];
        for s in &st {
            let top = if i == 0 { m } else { s[i - 1] };
            for x in 0..=top {
                let mut t = s.clone();
                t.push(x);
                nx.push(t);
            }
        }
        st = nx;
    }
    for s in st.iter_mut() {
        s.push(0);
    }
    let ix: HashMap<Vec<i32>, u32> = st.iter().enumerate().map(|(i, s)| (s.clone(), i as u32)).collect();
    let find = |t: Vec<i32>| *ix.get(&norm(t)).unwrap_or(&OUT);
    let (n, ns) = (st.len(), (1usize << (k - 1)) - 1);
    let mut g = G {
        k,
        n,
        ns,
        h: vec![],
        next: vec![],
        half: vec![],
        dbl: vec![],
        w0,
        st: vec![],
    };
    for s in &st {
        g.h.push(s[0] as f64 - s.iter().sum::<i32>() as f64 / k as f64);
        for a in 1..=ns {
            for side in 0..2 {
                g.next
                    .push(find((0..k).map(|i| s[i] + (((a >> i) & 1) ^ side) as i32).collect()));
            }
        }
        g.half.push(if s.iter().all(|x| x % 2 == 0) {
            find(s.iter().map(|x| x / 2).collect())
        } else {
            OUT
        });
        g.dbl.push(find(s.iter().map(|x| x * 2).collect()));
    }
    g.st = st;
    g
}
// one period down from the slice v0 at W0; with pol: best split and its margin over stopping, per clock and state
fn period(g: &G, v0: &Vec<f64>, c: f64, pol: Option<&mut Vec<Vec<(u8, f64)>>>) -> Vec<f64> {
    let top = 4 * g.w0;
    let mut u = vec![0.0; g.n];
    let mut p = vec![];
    for i in 0..g.n {
        u[i] = g.h[i] - c * (top as f64).sqrt();
        if g.half[i] != OUT {
            u[i] = u[i].max(2.0 * v0[g.half[i] as usize]);
        }
    }
    for w in (g.w0..top).rev() {
        let sw = c * (w as f64).sqrt();
        let mut x = vec![0.0; g.n];
        let mut r = vec![(0u8, f64::MIN); g.n];
        for i in 0..g.n {
            let mut b = f64::MIN;
            let mut q = 0u8;
            for a in 0..g.ns {
                let (c1, c2) = (g.next[(i * g.ns + a) * 2], g.next[(i * g.ns + a) * 2 + 1]);
                if c1 != OUT && c2 != OUT {
                    let z = 0.5 * (u[c1 as usize] + u[c2 as usize]);
                    if z > b + 1e-12 {
                        b = z;
                        q = a as u8 + 1;
                    }
                }
            }
            let s = g.h[i] - sw;
            x[i] = b.max(s);
            r[i] = (q, b - s);
        }
        u = x;
        p.push(r);
    }
    p.reverse();
    if let Some(z) = pol {
        *z = p;
    }
    u
}
fn beats(g: &G, c: f64) -> (bool, Vec<f64>) {
    // divergence, and the slice at the least increment
    let mut v: Vec<f64> = g.h.iter().map(|h| h - c * (g.w0 as f64).sqrt()).collect();
    let (mut low, mut keep, mut up) = (f64::MAX, v.clone(), 0);
    for it in 1..6000 {
        let u = period(g, &v, c, None);
        let d = u[0] - v[0];
        v = u;
        if v[0] >= 0.0 {
            return (true, keep);
        }
        if d < 1e-10 {
            return (false, keep);
        }
        if d < low {
            low = d;
            keep = v.clone();
            up = 0;
        } else if it > 10 {
            up += 1;
            if up > 12 {
                return (true, keep);
            }
        }
    }
    (false, keep)
}
type P = Vec<Vec<(u8, f64)>>;
// real flow: fraction moved per node given by f(t, i, mass); returns the multiplier and the stationary start
fn flow(
    g: &G,
    p: &P,
    y0: &Vec<f64>,
    reps: usize,
    f: &dyn Fn(usize, usize, f64) -> f64,
) -> (f64, Vec<f64>, Vec<Vec<f64>>) {
    let l = 3 * g.w0;
    let mut y = y0.clone();
    let mut lam = 0.0;
    let mut ms = vec![];
    for r in 0..reps {
        let mut m = y.clone();
        if r + 1 == reps {
            ms.clear();
        }
        for t in 0..l {
            if r + 1 == reps {
                ms.push(m.clone());
            }
            let mut u = vec![0.0; g.n];
            for i in 0..g.n {
                let q = m[i];
                if q == 0.0 || p[t][i].0 == 0 {
                    continue;
                }
                let e = f(t, i, q);
                if e > 0.0 {
                    for s in 0..2 {
                        u[g.next[(i * g.ns + p[t][i].0 as usize - 1) * 2 + s] as usize] += 0.5 * q * e;
                    }
                }
            }
            m = u;
        }
        let mut z = vec![0.0; g.n];
        for i in 0..g.n {
            if g.half[i] != OUT {
                z[g.half[i] as usize] = 2.0 * m[i];
            }
        }
        lam = z.iter().sum::<f64>();
        if lam <= 0.0 {
            return (0.0, y, ms);
        }
        for x in z.iter_mut() {
            *x /= lam;
        }
        y = z;
    }
    (lam, y, ms)
}
fn split(s: &Vec<i32>, a: usize) -> (usize, usize) {
    // the two sets, front-justified in each block of equal coordinates
    let k = s.len();
    let (mut x, mut y, mut i) = (0, 0, 0);
    while i < k {
        let mut e = i;
        while e < k && s[e] == s[i] {
            e += 1;
        }
        let c = (i..e).filter(|&j| (a >> j) & 1 == 1).count();
        for j in 0..c {
            x |= 1 << (i + j);
        }
        for j in 0..e - i - c {
            y |= 1 << (i + j);
        }
        i = e;
    }
    (x, y)
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let pu = |i: usize| a[i].parse::<usize>().unwrap();
    let (k, w0, bits) = (pu(1), pu(2), pu(6));
    let tau: f64 = a[7].parse().unwrap();
    let g = graph(k, w0, pu(3) as i32);
    let l = 3 * w0;
    let (mut lo, mut hi): (f64, f64) = (a[4].parse().unwrap(), a[5].parse().unwrap());
    while hi - lo > 2e-6 {
        let c = 0.5 * (lo + hi);
        if beats(&g, c).0 {
            lo = c
        } else {
            hi = c
        }
    }
    let v = beats(&g, lo).1;
    let mut p: P = vec![];
    period(&g, &v, lo, Some(&mut p));
    let mut y0 = vec![0.0; g.n];
    y0[0] = 1.0;
    let mut out: Vec<(f64, usize, String)> = vec![];
    for eps in [3e-5, 1e-4, 3e-4, 1e-3] {
        let (mut d0, mut d1) = (-0.2f64, 0.6f64);
        let mut y = y0.clone();
        for _ in 0..22 {
            let d = 0.5 * (d0 + d1);
            let r = flow(&g, &p, &y0, 14, &|t, i, q| {
                if q * (p[t][i].1 + d) > tau {
                    1.0
                } else {
                    0.0
                }
            });
            if r.0 > 1.0 + eps {
                d1 = d;
                y = r.1;
            } else {
                d0 = d;
            }
        }
        // both rules frozen on the masses of the flow at d1, then a fraction th on their difference
        let ms = flow(&g, &p, &y, 14, &|t, i, q| {
            if q * (p[t][i].1 + d1) > tau {
                1.0
            } else {
                0.0
            }
        })
        .2;
        let set = |d: f64| -> Vec<Vec<bool>> {
            (0..l)
                .map(|t| {
                    (0..g.n)
                        .map(|i| p[t][i].0 > 0 && ms[t][i] * (p[t][i].1 + d) > tau)
                        .collect()
                })
                .collect()
        };
        let (s0, s1) = (set(d0 - 1e-9), set(d1));
        let (mut t0, mut t1) = (0.0f64, 1.0f64);
        let fr = |t: usize, i: usize, th: f64| {
            if s0[t][i] {
                1.0
            } else if s1[t][i] {
                th
            } else {
                0.0
            }
        };
        for _ in 0..22 {
            let th = 0.5 * (t0 + t1);
            let r = flow(&g, &p, &y, 14, &|t, i, _| fr(t, i, th));
            if r.0 > 1.0 + eps {
                t1 = th;
            } else {
                t0 = th;
            }
        }
        let (lam, ys, _) = flow(&g, &p, &y, 30, &|t, i, _| fr(t, i, t1));
        let push = |yi: &Vec<u64>| -> (Vec<Vec<u64>>, Vec<u64>) {
            let mut m = yi.clone();
            let mut mv = vec![];
            for t in 0..l {
                let mut u = vec![0u64; g.n];
                let mut js = vec![0u64; g.n];
                for i in 0..g.n {
                    if m[i] < 2 {
                        continue;
                    }
                    let f = fr(t, i, t1);
                    if f == 0.0 {
                        continue;
                    }
                    let j = if f == 1.0 {
                        m[i] / 2
                    } else {
                        (m[i] as f64 * f / 2.0) as u64
                    };
                    js[i] = j;
                    for s in 0..2 {
                        u[g.next[(i * g.ns + p[t][i].0 as usize - 1) * 2 + s] as usize] += j;
                    }
                }
                m = u;
                mv.push(js);
            }
            (mv, m)
        };
        let mut yi: Vec<u64> = ys
            .iter()
            .map(|x| ((x * (1u64 << (bits - 1)) as f64) as u64) * 2)
            .collect();
        let mut settled = false;
        for _ in 0..4000 {
            let (_, z) = push(&yi);
            let mut ch = false;
            for i in 0..g.n {
                if yi[i] > 0 {
                    let c = if g.dbl[i] == OUT { 0 } else { 2 * z[g.dbl[i] as usize] };
                    if yi[i] > c {
                        yi[i] = c;
                        ch = true;
                    }
                }
            }
            if !ch {
                settled = true;
                break;
            }
        }
        let (mv, _) = push(&yi);
        let (mut num, mut den, mut cnt) = (0.0, 0.0, 0);
        let mut txt = format!("{} {}\n", g.k, w0);
        let show = |s: &Vec<i32>| s.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
        let c: Vec<usize> = (0..g.n).filter(|&i| yi[i] > 0).collect();
        txt += &format!("start {}\n", c.len());
        for i in c {
            txt += &format!("{} {}\n", show(&g.st[i]), yi[i]);
        }
        for t in 0..l {
            let dw = ((w0 + t + 1) as f64).sqrt() - ((w0 + t) as f64).sqrt();
            let c: Vec<usize> = (0..g.n).filter(|&i| mv[t][i] > 0).collect();
            txt += &format!("clock {} {}\n", w0 + t, c.len());
            cnt += c.len();
            for i in c {
                let j = mv[t][i];
                let (x, y) = split(&g.st[i], p[t][i].0 as usize);
                if x & y & 1 == 1 {
                    num += j as f64;
                }
                den += 2.0 * j as f64 * dw;
                txt += &format!("{} {} {} {}\n", show(&g.st[i]), x, y, j);
            }
        }
        let r = if den > 0.0 && settled { num / den } else { 0.0 };
        out.push((r, cnt, txt));
        println!("k {} W0 {} critical {:.5} bits {} tau {:.0e} eps {:.0e} | delta {:.5} multiplier {:.5} start {} ratio {:.6} moves {}", k, w0, lo, bits, tau, eps, d1, lam, yi.iter().sum::<u64>(), r, cnt);
    }
    out.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    std::fs::File::create(&a[8])
        .unwrap()
        .write_all(out[0].2.as_bytes())
        .unwrap();
}
