// The check of a certificate in the form meant for a proof kernel: integers only, no rounding, no division. Also the cost of this check.
// Input: the file of check.rs. The polynomials q, Q_A, E (times a positive constant) are homogeneous of degree d in l_0..l_{n-1} >= 0 after multiplication by
// powers of l_0 + .. + l_{n-1}, B is one in l_1..l_{n-1} (check.rs explains the coordinates). Rule: a polynomial whose coefficients are all >= 0 is >= 0; otherwise
// choose i, j and integers x, y >= 0, one of them 0: where 2^x l_j >= 2^y l_i write l_i = 2^x l_i' and l_j = l_j' + 2^y l_i', elsewhere l_j = 2^y l_j' and l_i = l_i' + 2^x l_j'
// (l_i', l_j' >= 0), and prove both. For B the coefficients of the pure powers must be > 0
// at the end, so that B > 0 off 0. The pair (i, j) is the one that leaves the fewest negative coefficients, among the edges of the simplex that are
// not much shorter than the longest (sizes below); the list of the pairs is the only data of the proof besides the certificate. Costs: additions in the substitutions, the largest integer met in bits, pieces (nodes of the tree, inner ones included).
// The operations on packed polynomials (all the coefficients in one natural number) are an estimate: Horner in one variable, six operations (mask, three shifts, two
// additions) for each degree, once more when a variable is scaled, on the positive and the negative part, and six for the test of a final piece.
// The last number is the largest coordinate, over all pieces, of the sum of the vertices of the piece: a polynomial with nonnegative coefficients of sum m has on the piece
// coefficients of sum at most m times this number to the power d.
// Usage: trees FILE [TREEFILE]
#[path = "check.rs"]
#[allow(dead_code)]
mod check;
use check::*;
use num_bigint::BigInt;
use std::collections::BTreeMap;

pub struct Lin {
    l: Vec<Vec<Vec<usize>>>,
    e: Vec<(usize, usize)>,
}
fn sub(b: &[BigInt], ls: &[Vec<usize>], up: bool, (x, y): (u32, u32), ops: &mut u64) -> Vec<BigInt> {
    // the new vertex is 2^x v_i + 2^y v_j. up: it replaces v_i, that is l_i = 2^x l_i', l_j = l_j' + 2^y l_i'; otherwise it replaces v_j, l_j = 2^y l_j', l_i = l_i' + 2^x l_j'.
    // On the monomials l_i^(s-t) l_j^t of one line: a shift, then additions of the neighbour, shifted
    let mut p = b.to_vec();
    let (own, other) = if up { (x, y) } else { (y, x) };
    for l in ls {
        let s = l.len() - 1;
        let at = |t: usize| if up { l[t] } else { l[s - t] };
        if own > 0 {
            for t in 0..s {
                p[at(t)] <<= own as usize * (s - t);
            }
        }
        for r in 0..s {
            for t in (r..s).rev() {
                if p[at(t + 1)] != BigInt::from(0) {
                    let v = &p[at(t + 1)] << other as usize;
                    p[at(t)] += v;
                    *ops += 1;
                }
            }
        }
    }
    p
}
// 2^x v_i + 2^y v_j, with one of x, y equal to 0 and the two terms of the same size up to a factor sqrt 2: the new vertex is near the middle of the edge
fn weights(p: &[f64], q: &[f64]) -> (u32, u32) {
    let a = (q.iter().sum::<f64>() / p.iter().sum::<f64>()).log2().round() as i32;
    (a.max(0) as u32, (-a).max(0) as u32)
}
fn join(p: &[f64], q: &[f64]) -> Vec<f64> {
    let (x, y) = weights(p, q);
    p.iter()
        .zip(q)
        .map(|(s, t)| s * 2f64.powi(x as i32) + t * 2f64.powi(y as i32))
        .collect()
}
fn negs(b: &[BigInt]) -> usize {
    b.iter().filter(|x| x.sign() == num_bigint::Sign::Minus).count()
}
struct Cost {
    nodes: u64,
    leaves: u64,
    ops: u64,
    big: u64,
    bits: u64,
    depth: usize,
    top: f64,
}
fn prove(
    b: Vec<BigInt>,
    v: Vec<Vec<f64>>,
    th: (f64, bool),
    ln: &Lin,
    idx: &[Vec<u8>],
    strict: bool,
    dp: usize,
    c: &mut Cost,
    tree: &mut String,
) -> bool {
    c.nodes += 1;
    c.depth = c.depth.max(dp);
    c.top = (0..v.len())
        .map(|k| v.iter().map(|w| w[k]).sum::<f64>())
        .fold(c.top, f64::max);
    c.bits = c.bits.max(b.iter().map(|x| x.bits()).max().unwrap());
    let pure = |b: &[BigInt]| {
        idx.iter().zip(b).all(|(e, x)| {
            e.iter().filter(|&&a| a > 0).count() != 1 || (*x > BigInt::from(0) || (!strict && *x == BigInt::from(0)))
        })
    };
    if !pure(&b) {
        return false;
    }
    if negs(&b) == 0 {
        c.leaves += 1;
        c.big += 6;
        tree.push('.');
        return true;
    }
    if dp > 30 {
        return false;
    }
    let (mut best, mut kb) = ((usize::MAX, usize::MAX), 0);
    let mut z = 0;
    // the vertices of the piece are v_i / (sum of v_i), and the new vertex is that of 2^x v_i + 2^y v_j (weights): the size of a cut is the smaller of its distances to the two ends,
    // in the coordinates y; a pair is a candidate if its size is at least th.0 times the largest
    let pos = |w: &[f64]| {
        let s: f64 = w.iter().sum();
        let mut a = 0.0;
        w[1..]
            .iter()
            .map(|x| {
                a += x / s;
                a
            })
            .collect::<Vec<f64>>()
    };
    let dist = |p: &[f64], q: &[f64]| p.iter().zip(q).map(|(x, y)| (x - y) * (x - y)).sum::<f64>().sqrt();
    let len: Vec<f64> =
        ln.e.iter()
            .zip(&ln.l)
            .map(|(&(i, j), l)| {
                if l.iter().all(|l| l.len() < 2) {
                    0.0
                } else {
                    let m = pos(&join(&v[i], &v[j]));
                    dist(&m, &pos(&v[i])).min(dist(&m, &pos(&v[j])))
                }
            })
            .collect();
    let lmax = len.iter().cloned().fold(0.0, f64::max);
    for k in 0..ln.e.len() {
        if len[k] < th.0 * lmax - 1e-12 || len[k] == 0.0 {
            continue;
        }
        let (p, q) = {
            let w = weights(&v[ln.e[k].0], &v[ln.e[k].1]);
            (sub(&b, &ln.l[k], true, w, &mut z), sub(&b, &ln.l[k], false, w, &mut z))
        };
        let (x, y) = (negs(&p), negs(&q));
        let s = if th.1 { (x.max(y), x + y) } else { (x + y, x.max(y)) };
        if s < best {
            best = s;
            kb = k;
        }
    }
    let (i, j) = ln.e[kb];
    let w = weights(&v[i], &v[j]);
    let d = idx[0].iter().map(|&a| a as u64).sum::<u64>();
    c.big += 2 * 6 * (d + 1) * (2 + (w.0 + w.1 > 0) as u64);
    let p = sub(&b, &ln.l[kb], true, w, &mut c.ops);
    let q = sub(&b, &ln.l[kb], false, w, &mut c.ops);
    tree.push_str(&format!("({i}{j}{})", w.0 as i32 - w.1 as i32));
    let sum = join(&v[i], &v[j]);
    let mut v1 = v.clone();
    v1[i] = sum.clone();
    let mut v2 = v;
    v2[j] = sum;
    prove(p, v1, th, ln, idx, strict, dp + 1, c, tree) && prove(q, v2, th, ln, idx, strict, dp + 1, c, tree)
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let c = read(&a[1]);
    let (n, d) = (c.n, c.d);
    let cb = c.t.iter().map(|t| t.1.bits()).max().unwrap();
    println!(
        "{}: n = {n}, degree {d}, {} coefficients of at most {cb} bits, R = {}/{}, P = {}/{}, unit 2^-{}",
        a[1],
        c.t.len(),
        c.rn,
        c.rd,
        c.pn,
        c.pd,
        c.s
    );
    let mut t = Cost {
        nodes: 0,
        leaves: 0,
        ops: 0,
        big: 0,
        bits: 0,
        depth: 0,
        top: 0.0,
    };
    let mut ok = true;
    let mut trees = String::new();
    let mut start = 0;
    for (name, parts, face) in conditions(&c) {
        let (idx, mut b) = homogeneous(n, d, &parts, face);
        let g = b.iter().fold(BigInt::from(0), |x, y| gcd(x, y.clone()));
        for x in b.iter_mut() {
            *x = &*x / &g;
        }
        start += b.len();
        let pos: BTreeMap<Vec<u8>, usize> = idx.iter().cloned().zip(0..).collect();
        let mut l = vec![];
        let mut e = vec![];
        for i in 0..n {
            for j in i + 1..n {
                let mut v = vec![];
                for x in &idx {
                    if x[j] == 0 {
                        let s = x[i];
                        v.push(
                            (0..=s)
                                .map(|t| {
                                    let mut f = x.clone();
                                    f[i] = s - t;
                                    f[j] = t;
                                    pos[&f]
                                })
                                .collect(),
                        );
                    }
                }
                l.push(v);
                e.push((i, j));
            }
        }
        let ln = Lin { l, e };
        let first = b.iter().map(|x| x.bits()).max().unwrap();
        let unit: Vec<Vec<f64>> = (0..n)
            .map(|i| (0..n).map(|j| if i == j { 1.0 } else { 0.0 }).collect())
            .collect();
        // the best of 22 rules for the choice of (i, j)
        let mut runs = vec![];
        for h in 0..22 {
            let th = ((h / 2) as f64 / 10.0, h % 2 == 1);
            let mut k = Cost {
                nodes: 0,
                leaves: 0,
                ops: 0,
                big: 0,
                bits: 0,
                depth: 0,
                top: 0.0,
            };
            let mut tr = String::new();
            let r = prove(b.clone(), unit.clone(), th, &ln, &idx, face, 0, &mut k, &mut tr);
            runs.push((!r, k.nodes, h, k, tr));
        }
        runs.sort_by_key(|r| (r.0, r.1, r.2));
        let (bad, _, _, k, tr) = runs.into_iter().next().unwrap();
        let r = !bad;
        ok &= r;
        trees.push_str(&format!("{name} {tr}\n"));
        println!("  {name}: {}, {} pieces, {} final, depth {}, {} additions, integers of {first} bits at the start and at most {}, vertices with sum at most {}", if r { "proved" } else { "NOT PROVED" }, k.nodes, k.leaves, k.depth, k.ops, k.bits, k.top);
        t.nodes += k.nodes;
        t.leaves += k.leaves;
        t.ops += k.ops;
        t.big += k.big;
        t.bits = t.bits.max(k.bits);
        t.depth = t.depth.max(k.depth);
        t.top = t.top.max(k.top);
    }
    println!("{}: {start} coefficients in all, {} pieces, {} final, depth {}, {} additions, or about {} operations on packed polynomials, integers of at most {} bits, vertices with sum at most {}", if ok { format!("ACCEPTED, price at most {}/{}", c.pn, c.pd) } else { "REJECTED".into() }, t.nodes, t.leaves, t.depth, t.ops, t.big, t.bits, t.top);
    if a.len() > 2 {
        std::fs::write(&a[2], trees).unwrap();
    }
}
fn gcd(a: BigInt, b: BigInt) -> BigInt {
    let (mut a, mut b) = (
        if a < BigInt::from(0) { -a } else { a },
        if b < BigInt::from(0) { -b } else { b },
    );
    while b != BigInt::from(0) {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}
