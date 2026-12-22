// Turns a certificate of search.rs into one whose moves all take half of the mass, and writes it as a Lean file for the check
// Cert.check of HorizonPrices/Experts/Flow/Check.lean.
// The data are then the regions: at each clock, for each class (A, B), the set of the states that move, as intervals of positions.
// The start is recomputed in integers. Nothing rests on this program: the Lean check computes every mass again.
// Usage: intervals CERT.txt NAME > FILE.lean   (NAME: the name of the certificate in Lean). The accepted bound is printed on stderr.
use std::collections::BTreeMap;
type B = Vec<bool>;
fn put(b: &mut B, x: u64, n: usize) {
    assert!(n == 64 || x >> n == 0);
    for i in 0..n {
        b.push((x >> i) & 1 == 1);
    }
}
fn hex(b: &B) -> String {
    let mut s = String::new();
    let mut any = false;
    let n = (b.len() + 3) / 4;
    for i in (0..n).rev() {
        let d = (0..4)
            .map(|j| (*b.get(4 * i + j).unwrap_or(&false) as u32) << j)
            .sum::<u32>();
        if d != 0 || any || i == 0 {
            any = true;
            s.push(std::char::from_digit(d, 16).unwrap());
        }
    }
    format!("0x{}", s)
}
fn root(v: u64) -> (u128, u128) {
    let v = v as u128 * 10u128.pow(18);
    let (mut lo, mut hi) = (0u128, 1u128 << 62);
    while hi - lo > 1 {
        let q = (lo + hi) / 2;
        if q * q <= v {
            lo = q
        } else {
            hi = q
        }
    }
    (lo, if lo * lo == v { lo } else { lo + 1 })
}
fn bits(x: u64) -> usize {
    64 - x.leading_zeros() as usize
}
struct Cl {
    a: u64,
    b: u64,
    kinds: Vec<u8>,
    da: i64,
    db: i64,
    gain: bool,
}
fn main() {
    let ar: Vec<String> = std::env::args().collect();
    let txt = std::fs::read_to_string(&ar[1]).unwrap();
    let mut ln = txt.lines();
    let nums = |l: &str| -> Vec<u64> { l.split_whitespace().filter_map(|x| x.parse().ok()).collect() };
    let h = nums(ln.next().unwrap());
    let (k, w0) = (h[0] as usize, h[1]);
    let r = k - 1;
    let c = nums(ln.next().unwrap())[0];
    let st: Vec<Vec<u64>> = (0..c).map(|_| nums(ln.next().unwrap())).collect();
    let sl: Vec<Vec<Vec<u64>>> = (w0..4 * w0)
        .map(|_| {
            let c = nums(ln.next().unwrap())[1];
            (0..c).map(|_| nums(ln.next().unwrap())).collect()
        })
        .collect();
    let gap = |s: &Vec<u64>, i: usize| s[i] - s[i + 1];
    // one base for each gap; the least varying gaps last
    let m: Vec<u64> = (0..r)
        .map(|i| {
            (sl.iter().flatten().map(|s| gap(s, i)).max().unwrap() + 2)
                .max(st.iter().map(|s| 2 * gap(s, i)).max().unwrap() + 1)
                .max(3)
        })
        .collect();
    let d: Vec<u64> = (0..r).map(|i| m[..i].iter().product()).collect();
    let total: u64 = m.iter().product();
    let pos = |s: &Vec<u64>| (0..r).map(|i| gap(s, i) * d[i]).sum::<u64>() as usize;
    let bit = |x: u64, i: usize| ((x >> i) & 1) as i64;
    let mut ix: Vec<(u64, u64)> = sl.iter().flatten().map(|s| (s[k], s[k + 1])).collect();
    ix.sort();
    let mut cnt: BTreeMap<(u64, u64), usize> = BTreeMap::new();
    for x in &ix {
        *cnt.entry(*x).or_insert(0) += 1;
    }
    let mut ord: Vec<_> = cnt.iter().map(|(x, n)| (*n, *x)).collect();
    ord.sort(); // the most used class last
    let cl: Vec<Cl> = ord
        .iter()
        .map(|&(_, (a, b))| {
            let mut kinds = vec![2u8; r];
            let mut c = 0;
            for i in 0..r {
                if bit(a, i) < bit(a, i + 1) || bit(b, i) < bit(b, i + 1) {
                    kinds[i] = 1;
                }
            }
            for i in 0..r {
                c += bit(a, i) + bit(b, i);
                if c != i as i64 + 1 {
                    kinds[i] = 0;
                }
            }
            let sh = |x: u64| (0..r).map(|i| (bit(x, i) - bit(x, i + 1)) * d[i] as i64).sum();
            Cl {
                a,
                b,
                kinds,
                da: sh(a),
                db: sh(b),
                gain: a & b & 1 == 1,
            }
        })
        .collect();
    let of: BTreeMap<(u64, u64), usize> = cl.iter().enumerate().map(|(i, c)| ((c.a, c.b), i)).collect();
    let allowed = |c: &Cl, i: usize| -> bool {
        let mut x = i as u64;
        (0..r).all(|q| {
            let g = x % m[q];
            x /= m[q];
            g + 2 <= m[q]
                && match c.kinds[q] {
                    0 => g == 0,
                    1 => g > 0,
                    _ => true,
                }
        })
    };
    let ok: Vec<Vec<bool>> = cl
        .iter()
        .map(|c| (0..total as usize).map(|i| allowed(c, i)).collect())
        .collect();
    // the policy: class of every state that moves, at each clock
    let n = total as usize;
    let pol: Vec<Vec<u8>> = sl
        .iter()
        .map(|s| {
            let mut v = vec![255u8; n];
            for x in s {
                v[pos(x)] = of[&(x[k], x[k + 1])] as u8;
            }
            v
        })
        .collect();
    let push = |y: &Vec<u64>| -> (Vec<u64>, Vec<Vec<u64>>) {
        let mut a = y.clone();
        let mut keep = vec![];
        for p in &pol {
            keep.push(a.clone());
            let mut u = vec![0u64; n];
            for i in 0..n {
                if p[i] != 255 && a[i] > 1 {
                    let c = &cl[p[i] as usize];
                    let j = a[i] / 2;
                    u[(i as i64 + c.da) as usize] += j;
                    u[(i as i64 + c.db) as usize] += j;
                }
            }
            a = u;
        }
        (a, keep)
    };
    let dbl = |i: usize| -> Option<usize> {
        let (mut x, mut t) = (i as u64, 0);
        for q in 0..r {
            let g = 2 * (x % m[q]);
            x /= m[q];
            if g >= m[q] {
                return None;
            }
            t += g * d[q];
        }
        Some(t as usize)
    };
    // the largest start that is reproduced: iterate the map, normalized, then cut down in integers
    let mass0: u64 = 1 << 28;
    let mut y = vec![0u64; n];
    for s in &st {
        y[pos(s)] = s[k];
    }
    for _ in 0..60 {
        let (z, _) = push(&y);
        let mut v: Vec<f64> = (0..n).map(|i| dbl(i).map_or(0.0, |t| 2.0 * z[t] as f64)).collect();
        let t: f64 = v.iter().sum();
        if t == 0.0 {
            break;
        }
        for x in v.iter_mut() {
            *x *= (mass0 as f64 - 4e3) / t;
        }
        y = v.iter().map(|x| (*x as u64) / 2 * 2).collect();
    }
    let mut rounds = 0;
    loop {
        let (z, _) = push(&y);
        let mut ch = false;
        for i in 0..n {
            if y[i] > 0 {
                let c = dbl(i).map_or(0, |t| 2 * z[t]);
                if y[i] > c {
                    y[i] = c;
                    ch = true;
                }
            }
        }
        rounds += 1;
        if !ch || rounds > 20000 {
            break;
        }
    }
    let (_, keep) = push(&y);
    let mass: u64 = y.iter().sum();
    let beta = bits(mass) + 1;
    // intervals: a class may cover the states with a mass of at most 1, those it does not allow and those already served
    let (mut ni, mut ne) = (0usize, 0usize);
    let (mut gain, mut cost) = (0u128, 0u128);
    let mut maxlen = 1u64;
    let mut rows: Vec<Vec<(usize, Vec<(u64, u64)>)>> = vec![];
    for (t, p) in pol.iter().enumerate() {
        let a = &keep[t];
        let mut es = vec![];
        let mut js = 0u128;
        for (ci, c) in cl.iter().enumerate() {
            let mut v: Vec<(u64, u64)> = vec![];
            let mut open: Option<(usize, usize)> = None;
            for i in 0..=n {
                let (must, never) = if i == n {
                    (false, true)
                } else {
                    let live = a[i] > 1 && ok[ci][i];
                    (live && p[i] as usize == ci, live && !(p[i] as usize <= ci))
                };
                if never {
                    if let Some((x, y)) = open.take() {
                        v.push((x as u64, (y - x + 1) as u64));
                    }
                } else if must {
                    open = Some(match open {
                        None => (i, i),
                        Some((x, _)) => (x, i),
                    });
                    js += (a[i] / 2) as u128;
                    if c.gain {
                        gain += (a[i] / 2) as u128;
                    }
                }
            }
            if !v.is_empty() {
                ni += v.len();
                ne += 1;
                maxlen = maxlen.max(v.iter().map(|x| x.1).max().unwrap());
                es.push((ci, v));
            }
        }
        cost += js * (root(w0 + t as u64 + 1).1 - root(w0 + t as u64).0);
        rows.push(es);
    }
    let best = if cost > 0 && rounds <= 20000 {
        gain * 10u128.pow(15) / (2 * cost)
    } else {
        0
    };
    let (pb, lb) = (bits(total), bits(maxlen));
    let f = pb + lb;
    eprintln!("{}: k {} W0 {} bases {:?} digit {} bits, numbers of {} bytes; mass {} after {} rounds; {} moves in the original, {} classes, {} entries, {} intervals of {} bits; bound {}/1000000", ar[2], k, w0, m, beta, total as usize * beta / 8, mass, rounds, sl.iter().map(|s| s.len()).sum::<usize>(), cl.len(), ne, ni, f, best);
    // the Lean file
    let bools = |x: u64| {
        format!(
            "[{}]",
            (0..k)
                .map(|i| if bit(x, i) == 1 { "true" } else { "false" })
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    // exchanges of neighbours that bring the complement of A to B
    let swaps = |a: u64, b: u64| -> Vec<usize> {
        let mut c: Vec<i64> = (0..k).map(|i| 1 - bit(a, i)).collect();
        let mut v = vec![];
        for i in 0..k {
            let j = (i..k).find(|&j| c[j] == bit(b, i)).expect("A and B do not match");
            for q in (i..j).rev() {
                c.swap(q, q + 1);
                v.push(q);
            }
        }
        v
    };
    println!("/-\nCopyright (c) 2026 mt0-svg. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: mt0-svg\n-/\nmodule\n\npublic import HorizonPrices.Experts.Flow.Check\n\n@[expose] public section\n\n/-!\n# A flow certificate for {} experts\n\nWritten by `code/flows/intervals.rs` from `code/flows/{}`. The proof is the evaluation of the check by the\nkernel.\n-/\n\nnamespace HorizonPrices.Flow\n", k, ar[1].rsplit('/').next().unwrap());
    println!("/-- {} experts, clocks {} to {}. -/\ndef {} : Cert where\n  num := {}\n  β := {}\n  M := {:?}\n  pb := {}\n  lb := {}\n  W := {}", k, w0, 4 * w0 - 1, ar[2], best, beta, m, pb, lb, w0);
    println!(
        "  cls := [\n    {}]",
        cl.iter()
            .map(|c| format!("⟨{}, {:?}⟩", bools(c.a), swaps(c.a, c.b)))
            .collect::<Vec<_>>()
            .join(",\n    ")
    );
    println!(
        "  start := [\n    {}]",
        (0..n)
            .filter(|&i| y[i] > 0)
            .map(|i| {
                let mut x = i as u64;
                let g: Vec<u64> = (0..r)
                    .map(|q| {
                        let g = x % m[q];
                        x /= m[q];
                        g
                    })
                    .collect();
                format!("({:?}, {})", g, y[i] / 2)
            })
            .collect::<Vec<_>>()
            .join(",\n    ")
    );
    println!(
        "  sl := [\n    {}]\n",
        rows.iter()
            .enumerate()
            .map(|(t, es)| {
                let w = w0 + t as u64;
                format!(
                    "⟨{}, {}, [{}]⟩",
                    root(w).0,
                    root(w + 1).1,
                    es.iter()
                        .map(|(ci, v)| {
                            let mut b: B = vec![];
                            for &(x, l) in v {
                                put(&mut b, x, pb);
                                put(&mut b, l, lb);
                            }
                            format!("⟨{}, {}, {}⟩", ci, v.len(), hex(&b))
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            })
            .collect::<Vec<_>>()
            .join(",\n    ")
    );
    println!(
        "theorem {}_check : {}.check = true := by decide +kernel\n\nend HorizonPrices.Flow",
        ar[2], ar[2]
    );
}
