// Exact check of a polynomial certificate for the price of n experts (paper, Theorem 12.1). Integer arithmetic only.
// File: line 1 "n d rn rd pn pd s": degree d, R = rn/rd, P = pn/pd; then one line "e_2 .. e_n C" per monomial,
// f(y) = sum C/2^s * prod_j p_j(y - mean y)^e_j, p_j the power sums. With an eighth number 1 on line 1, p_j(Y) in place of p_j(y - mean y), Y = (n/R) (y - mean y):
// this form keeps the powers of n and R out of the integers.
// Sorted points 0 = y_1 <= ... <= y_n <= R are y = R sum_j l_j w_j, w_j = 1 on the last n - j coordinates (j = 1..n-1), 0 elsewhere, l_j >= 0,
// l_0 = 1 - sum l_j >= 0: a simplex. The polynomials
//   q = y.grad f - f,   Q_A = y.grad f - f - D^2 f[u_A, u_A] (one A for each split),   E = f - mean y + P,   on the simplex, and   B = d_n f - 1/n on its face l_0 = 0
// are written in Bernstein form of degree d, all of them times a positive constant, and proved positive by bisection of the simplex.
// After the exact computation of the coefficients they are rounded down to multiples of a unit; a mean is rounded down too. Every number is then a lower bound
// of a true Bernstein coefficient, and a polynomial is at least the least of its coefficients.
// Usage: check FILE [CUTS]
use num_bigint::BigInt;
use std::collections::BTreeMap;
pub type Poly = BTreeMap<Vec<u8>, BigInt>; // in l_0..l_{n-1}

fn add(a: &mut Poly, b: &Poly, c: &BigInt) {
    for (k, v) in b {
        let e = a.entry(k.clone()).or_default();
        *e += v * c;
    }
    a.retain(|_, v| *v != BigInt::from(0));
}
fn mul(a: &Poly, b: &Poly) -> Poly {
    let mut r = Poly::new();
    for (k, v) in a {
        for (l, w) in b {
            let m: Vec<u8> = k.iter().zip(l).map(|(x, y)| x + y).collect();
            *r.entry(m).or_default() += v * w;
        }
    }
    r.retain(|_, v| *v != BigInt::from(0));
    r
}
fn cst(n: usize, c: i64) -> Poly {
    let mut r = Poly::new();
    if c != 0 {
        r.insert(vec![0; n], BigInt::from(c));
    }
    r
}
fn jet(a: &[Poly; 3], b: &[Poly; 3]) -> [Poly; 3] {
    let one = BigInt::from(1);
    let two = BigInt::from(2);
    let mut d1 = mul(&a[0], &b[1]);
    add(&mut d1, &mul(&a[1], &b[0]), &one);
    let mut d2 = mul(&a[0], &b[2]);
    add(&mut d2, &mul(&a[1], &b[1]), &two);
    add(&mut d2, &mul(&a[2], &b[0]), &one);
    [mul(&a[0], &b[0]), d1, d2]
}
pub struct Cert {
    pub y: bool,
    pub n: usize,
    pub d: usize,
    pub rn: i64,
    pub rd: i64,
    pub pn: i64,
    pub pd: i64,
    pub s: u32,
    pub t: Vec<(Vec<usize>, BigInt)>,
}
pub fn read(f: &str) -> Cert {
    let s = std::fs::read_to_string(f).unwrap();
    let mut l = s.lines();
    let h: Vec<i64> = l
        .next()
        .unwrap()
        .split_whitespace()
        .map(|x| x.parse().unwrap())
        .collect();
    let n = h[0] as usize;
    let t = l
        .filter(|x| !x.trim().is_empty())
        .map(|x| {
            let w: Vec<&str> = x.split_whitespace().collect();
            assert!(w.len() == n);
            (
                (0..n - 1).map(|i| w[i].parse().unwrap()).collect(),
                w[n - 1].parse().unwrap(),
            )
        })
        .collect();
    assert!((h.len() == 7 || h.len() == 8 && h[7] == 1) && n >= 2 && h[2..].iter().all(|&x| x > 0));
    Cert {
        y: h.len() == 8,
        n,
        d: h[1] as usize,
        rn: h[2],
        rd: h[3],
        pn: h[4],
        pd: h[5],
        s: h[6] as u32,
        t,
    }
}
// out[i] is homogeneous of degree i in l_1..l_{n-1}; a derivative lowers the degree by one.
// sum over the monomials of C rn^k (rd n)^(d-k) (a (k-1) f_k + b1 D f_k[U] + b2 D^2 f_k[U,U] + c f_k) in Y = n (v - mean v), by degree k; U integer of sum 0
fn combine(c: &Cert, u: &[i64], a: i64, b1: i64, b2: i64, c0: i64) -> Vec<Poly> {
    let n = c.n;
    let one = BigInt::from(1);
    // Y_i = n v_i - sum v, v_i = l_1 + .. + l_{i-1} (i = 1..n)
    let y: Vec<Poly> = (0..n)
        .map(|i| {
            let mut r = Poly::new();
            for j in 1..n {
                let mut e = vec![0u8; n];
                e[j] = 1;
                let v = (if i >= j { n as i64 } else { 0 }) - (n - j) as i64;
                if v != 0 {
                    r.insert(e, BigInt::from(v));
                }
            }
            r
        })
        .collect();
    let mut yp: Vec<Vec<Poly>> = vec![vec![cst(n, 1); n]];
    for j in 1..=n {
        let l: Vec<Poly> = (0..n).map(|i| mul(&yp[j - 1][i], &y[i])).collect();
        yp.push(l);
    }
    let pj: Vec<[Poly; 3]> = (2..=n)
        .map(|j| {
            let mut r = [Poly::new(), Poly::new(), Poly::new()];
            for i in 0..n {
                add(&mut r[0], &yp[j][i], &one);
                add(&mut r[1], &yp[j - 1][i], &BigInt::from(j as i64 * u[i]));
                add(
                    &mut r[2],
                    &yp[j - 2][i],
                    &BigInt::from((j * (j - 1)) as i64 * u[i] * u[i]),
                );
            }
            r
        })
        .collect();
    let unit = [cst(n, 1), Poly::new(), Poly::new()];
    let pw: Vec<Vec<[Poly; 3]>> = (0..n - 1)
        .map(|i| {
            let mut v = vec![unit.clone()];
            for _ in 0..c.d / (i + 2) {
                let w = jet(v.last().unwrap(), &pj[i]);
                v.push(w);
            }
            v
        })
        .collect();
    let mut out = vec![Poly::new(); c.d + 1];
    for (e, co) in &c.t {
        let k: usize = e.iter().enumerate().map(|(i, a)| (i + 2) * a).sum();
        assert!(k <= c.d);
        let mut r = unit.clone();
        for (i, a) in e.iter().enumerate() {
            if *a > 0 {
                r = jet(&r, &pw[i][*a]);
            }
        }
        let w = if c.y {
            co.clone()
        } else {
            co * BigInt::from(c.rn).pow(k as u32) * BigInt::from(c.rd * n as i64).pow((c.d - k) as u32)
        };
        add(&mut out[k], &r[0], &(&w * (a * (k as i64 - 1) + c0)));
        if k >= 2 {
            add(&mut out[k - 1], &r[1], &(&w * b1));
            add(&mut out[k - 2], &r[2], &(&w * b2));
        }
    }
    out
}
fn index(n: usize, d: usize) -> Vec<Vec<u8>> {
    fn rec(j: usize, l: usize, c: &mut Vec<u8>, o: &mut Vec<Vec<u8>>) {
        if j == 0 {
            c[0] = l as u8;
            o.push(c.clone());
            return;
        }
        for a in 0..=l {
            c[j] = a as u8;
            rec(j - 1, l - a, c, o);
        }
    }
    let mut o = vec![];
    rec(n - 1, d, &mut vec![0; n], &mut o);
    o
}

// the coefficients of a condition, made homogeneous of degree d by powers of l_0 + .. + l_{n-1}
pub fn homogeneous(n: usize, d: usize, parts: &[Poly], face: bool) -> (Vec<Vec<u8>>, Vec<BigInt>) {
    let one = BigInt::from(1);
    let mut sig = Poly::new();
    for j in 0..n {
        let mut e = vec![0u8; n];
        e[j] = 1;
        sig.insert(e, one.clone());
    }
    let mut t = Poly::new();
    for k in 0..=d {
        if k > 0 {
            t = mul(&t, &sig);
        }
        add(&mut t, &parts[k], &one);
    }
    assert!(t.keys().all(|e| e.iter().map(|&a| a as usize).sum::<usize>() == d));
    let idx: Vec<Vec<u8>> = index(n, d).into_iter().filter(|e| !face || e[0] == 0).collect();
    let b = idx.iter().map(|e| t.get(e).cloned().unwrap_or_default()).collect();
    (idx, b)
}
// Bernstein coefficients times d! and a positive constant, rounded down
fn bernstein(n: usize, d: usize, parts: &[Poly], face: bool) -> (Vec<Vec<u8>>, Vec<i128>) {
    let (idx, t) = homogeneous(n, d, parts, face);
    let fact = |a: u8| (1..=a as u64).fold(BigInt::from(1), |x, y| x * y);
    let b: Vec<BigInt> = idx
        .iter()
        .zip(t)
        .map(|(e, x)| e.iter().fold(x, |x, &a| x * fact(a)))
        .collect();
    let bits = b.iter().map(|x| x.bits()).max().unwrap() as i64;
    let sh = bits - 100;
    (
        idx,
        b.iter()
            .map(|x| {
                let y = if sh > 0 { x >> sh as u64 } else { x.clone() };
                i128::try_from(y).unwrap()
            })
            .collect(),
    )
}
struct Lines {
    l: Vec<Vec<Vec<usize>>>,
    e: Vec<(usize, usize)>,
}
fn lines(idx: &[Vec<u8>], n: usize) -> Lines {
    let pos: BTreeMap<Vec<u8>, usize> = idx.iter().cloned().zip(0..).collect();
    let mut l = vec![];
    let mut ed = vec![];
    for i in 0..n {
        for j in i + 1..n {
            let mut v = vec![];
            for e in idx {
                if e[j] == 0 {
                    let s = e[i];
                    v.push(
                        (0..=s)
                            .map(|t| {
                                let mut f = e.clone();
                                f[i] = s - t;
                                f[j] = t;
                                pos[&f]
                            })
                            .collect(),
                    );
                }
            }
            l.push(v);
            ed.push((i, j));
        }
    }
    Lines { l, e: ed }
}
// halves of the simplex by the midpoint m of the edge (i, j): (j replaced by m, i replaced by m)
fn split(b: &[i128], ls: &[Vec<usize>]) -> (Vec<i128>, Vec<i128>) {
    let mut p = b.to_vec();
    let mut q = b.to_vec();
    let mut w: Vec<i128> = vec![];
    for l in ls {
        let s = l.len() - 1;
        w.clear();
        w.extend(l.iter().map(|&i| b[i]));
        for r in 0..=s {
            p[l[r]] = w[0];
            q[l[s - r]] = w[s - r];
            for t in 0..s - r {
                w[t] = (w[t] + w[t + 1]) >> 1;
            }
        }
    }
    (p, q)
}
fn prove(name: &str, n: usize, idx: &[Vec<u8>], b: Vec<i128>, face: bool, cuts: &mut Vec<Vec<f64>>) -> bool {
    let ln = lines(idx, n);
    let mut vert: Vec<Vec<f64>> = (0..n)
        .map(|j| (0..n).map(|i| if i >= j && j > 0 { 1.0 } else { 0.0 }).collect())
        .collect();
    if face {
        vert[0] = vec![f64::NAN; n];
    }
    let scale = *b.iter().map(|x| x.unsigned_abs()).max().as_ref().unwrap() as f64;
    let (mut boxes, mut depth, mut least) = (0u64, 0usize, f64::MAX);
    let mut st = vec![(b, vert, 0usize)];
    let mut fails = 0;
    while let Some((b, v, dp)) = st.pop() {
        let m = *b.iter().min().unwrap();
        boxes += 1;
        depth = depth.max(dp);
        if m > 0 {
            least = least.min(m as f64 / scale);
            continue;
        }
        let neg = idx
            .iter()
            .zip(&b)
            .any(|(e, &c)| c <= 0 && e.iter().filter(|&&a| a > 0).count() == 1);
        if neg || dp > 60 {
            for (e, &c) in idx.iter().zip(&b) {
                if c <= 0 && e.iter().filter(|&&a| a > 0).count() == 1 {
                    let w = &v[e.iter().position(|&a| a > 0).unwrap()];
                    if !cuts.contains(w) {
                        cuts.push(w.clone());
                    }
                }
            }
            fails += 1;
            if fails >= 200 {
                break;
            }
            continue;
        }
        // the longest edge; this choice has no part in the proof
        let (mut be, mut bl) = (0, -1.0);
        for (k, &(i, j)) in ln.e.iter().enumerate() {
            if face && i == 0 {
                continue;
            }
            let l: f64 = v[i].iter().zip(&v[j]).map(|(x, y)| (x - y) * (x - y)).sum();
            if l > bl + 1e-12 {
                bl = l;
                be = k;
            }
        }
        let (i, j) = ln.e[be];
        let (p, q) = split(&b, &ln.l[be]);
        let mid: Vec<f64> = v[i].iter().zip(&v[j]).map(|(x, y)| 0.5 * (x + y)).collect();
        let mut v1 = v.clone();
        v1[j] = mid.clone();
        let mut v2 = v;
        v2[i] = mid;
        st.push((p, v1, dp + 1));
        st.push((q, v2, dp + 1));
    }
    if fails > 0 {
        println!("  {name}: NOT PROVED, a value at a vertex is not positive or the depth is 60, in {fails} simplices, near y/R = {:.3?}", cuts.last());
        return false;
    }
    println!("  {name}: positive, {boxes} simplices, depth {depth}, least final coefficient {least:.1e} of the largest first one");
    true
}
// the polynomials to prove positive, by degree in l_1..l_{n-1}, times a positive constant; the last one on the face l_0 = 0
pub fn conditions(c: &Cert) -> Vec<(String, Vec<Poly>, bool)> {
    let (n, d) = (c.n, c.d);
    let mut out = vec![];
    // q = y.grad f - f, times 2^s (rd n)^d
    out.push(("q".to_string(), combine(c, &vec![0i64; n], 1, 0, 0, 0), false));
    // Q_A times 2^s (rd n)^d rn^2; u_A = U/n, y = (R/n) Y
    for a in 1..(1usize << (n - 1)) {
        let sz = (a.count_ones()) as i64;
        let u: Vec<i64> = (0..n).map(|i| n as i64 * (a >> i & 1) as i64 - sz).collect();
        let nm: Vec<String> = (0..n)
            .filter(|i| a >> i & 1 == 1)
            .map(|i| (i + 1).to_string())
            .collect();
        out.push((
            format!("Q, A = {{{}}}", nm.join(",")),
            combine(c, &u, c.rn * c.rn, 0, -c.rd * c.rd, 0),
            false,
        ));
    }
    let dn = c.rd * n as i64;
    let two = BigInt::from(2).pow(c.s)
        * if c.y {
            BigInt::from(1)
        } else {
            BigInt::from(dn).pow(d as u32)
        };
    let zero = vec![0i64; n];
    let lin = |k: &BigInt| {
        let mut r = Poly::new();
        for j in 1..n {
            let mut e = vec![0u8; n];
            e[j] = 1;
            r.insert(e, k * (n - j) as i64);
        }
        r
    };
    // the factor (rd n)^d is there in the first form of the file only
    // E times 2^s (rd n)^d pd rd n; mean y = (R/n) sum v, sum v = sum_j (n - j) l_j
    let mut parts = combine(c, &zero, 0, 0, 0, c.pd * dn);
    add(&mut parts[0], &cst(n, 1), &(&two * c.pn * dn));
    add(&mut parts[1], &lin(&(-&two * c.rn * c.pd)), &BigInt::from(1));
    out.push(("E".to_string(), parts, false));
    // B times 2^s (rd n)^d n R rd
    let u: Vec<i64> = (0..n).map(|i| if i == n - 1 { n as i64 - 1 } else { -1 }).collect();
    let mut parts = combine(c, &u, 0, n as i64 * c.rd, 0, 0);
    add(&mut parts[0], &cst(n, 1), &(-&two * c.rn));
    out.push(("B on the face".to_string(), parts, true));
    out
}
fn main() {
    let f = std::env::args().nth(1).unwrap();
    let c = read(&f);
    let (n, d) = (c.n, c.d);
    let mut ok = true;
    let mut cuts: Vec<Vec<f64>> = vec![];
    println!(
        "{f}: n = {n}, degree {d}, {} coefficients, R = {}/{}, P = {}/{}, denominator 2^{}",
        c.t.len(),
        c.rn,
        c.rd,
        c.pn,
        c.pd,
        c.s
    );
    for (name, parts, face) in conditions(&c) {
        let (idx, b) = bernstein(n, d, &parts, face);
        ok &= prove(&name, n, &idx, b, face, &mut cuts);
    }
    println!(
        "{}",
        if ok {
            format!("ACCEPTED: the price of {n} experts is at most {}/{}", c.pn, c.pd)
        } else {
            "REJECTED".into()
        }
    );
    // the points where a condition fails, for the next linear program
    if let Some(g) = std::env::args().nth(2) {
        let r = c.rn as f64 / c.rd as f64;
        let s: String = cuts
            .iter()
            .map(|v| v.iter().map(|x| format!("{:.12}", x * r)).collect::<Vec<_>>().join(" ") + "\n")
            .collect();
        use std::io::Write;
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(g)
            .unwrap()
            .write_all(s.as_bytes())
            .unwrap();
    }
}
