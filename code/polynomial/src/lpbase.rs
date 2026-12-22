// The symmetric polynomials, the rows of the conditions (i), (ii), (iii) of Theorem 1.11 of the paper at a point, and the call of the solver.
use clarabel::algebra::*;
use clarabel::solver::*;

pub struct Basis {
    pub n: usize,
    pub ex: Vec<Vec<usize>>,
    pub deg: Vec<usize>,
}
impl Basis {
    pub fn new(n: usize, d: usize) -> Basis {
        let mut ex = vec![];
        let mut cur = vec![0usize; n - 1];
        fn rec(j: usize, n: usize, left: usize, cur: &mut Vec<usize>, ex: &mut Vec<Vec<usize>>) {
            if j > n {
                ex.push(cur.clone());
                return;
            }
            for a in 0..=left / j {
                cur[j - 2] = a;
                rec(j + 1, n, left - a * j, cur, ex);
            }
            cur[j - 2] = 0;
        }
        rec(2, n, d, &mut cur, &mut ex);
        let dg = |e: &Vec<usize>| e.iter().enumerate().map(|(i, a)| (i + 2) * a).sum::<usize>();
        ex.sort_by_key(|e| (dg(e), e.clone()));
        let deg = ex.iter().map(dg).collect();
        Basis { n, ex, deg }
    }
    // value, D[u], D^2[u,u] of every monomial at the centred point y
    pub fn eval(&self, y: &[f64], u: &[f64]) -> Vec<[f64; 3]> {
        let n = self.n;
        let dmax = *self.deg.iter().max().unwrap();
        // jets of p_j^a
        let mut pw: Vec<Vec<[f64; 3]>> = vec![];
        for j in 2..=n {
            let (mut p, mut p1, mut p2) = (0.0, 0.0, 0.0);
            for i in 0..n {
                let t = y[i].powi(j as i32 - 2);
                p += t * y[i] * y[i];
                p1 += j as f64 * t * y[i] * u[i];
                p2 += (j * (j - 1)) as f64 * t * u[i] * u[i];
            }
            let mut v = vec![[1.0, 0.0, 0.0]];
            for _ in 0..dmax / j {
                let l = *v.last().unwrap();
                v.push(mul(l, [p, p1, p2]));
            }
            pw.push(v);
        }
        self.ex
            .iter()
            .map(|e| {
                let mut r = [1.0, 0.0, 0.0];
                for (i, a) in e.iter().enumerate() {
                    if *a > 0 {
                        r = mul(r, pw[i][*a]);
                    }
                }
                r
            })
            .collect()
    }
}
fn mul(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[0] * b[0],
        a[0] * b[1] + a[1] * b[0],
        a[0] * b[2] + 2.0 * a[1] * b[1] + a[2] * b[0],
    ]
}

pub fn grid(n: usize, m: usize, r: f64) -> Vec<Vec<f64>> {
    // sorted points 0 = y_1 <= ... <= y_n <= r on the lattice r/m
    let mut out = vec![];
    let mut cur = vec![0usize; n];
    fn rec(j: usize, n: usize, m: usize, r: f64, cur: &mut Vec<usize>, out: &mut Vec<Vec<f64>>) {
        if j == n {
            out.push(cur.iter().map(|&x| x as f64 * r / m as f64).collect());
            return;
        }
        for a in cur[j - 1]..=m {
            cur[j] = a;
            rec(j + 1, n, m, r, cur, out);
        }
    }
    rec(1, n, m, r, &mut cur, &mut out);
    out
}

pub fn rows(b: &Basis, y0: &[f64], r: f64, eps: f64, eps3: f64) -> Vec<(Vec<f64>, f64)> {
    // rows (a, c) meaning a.x >= c, x = (coefficients, P)
    let n = b.n;
    let mean = y0.iter().sum::<f64>() / n as f64;
    let y: Vec<f64> = y0.iter().map(|t| t - mean).collect();
    let nb = b.ex.len();
    let mut out: Vec<(Vec<f64>, f64)> = vec![];
    for a in 1..(1usize << (n - 1)) {
        // the last expert is not in A; equal coordinates among the others: one representative
        let sz = (0..n).filter(|i| a >> i & 1 == 1).count() as f64;
        let u: Vec<f64> = (0..n).map(|i| (a >> i & 1) as f64 - sz / n as f64).collect();
        if (1..n - 1).any(|i| y0[i] == y0[i - 1] && (a >> i & 1) > (a >> (i - 1) & 1)) {
            continue;
        }
        let j = b.eval(&y, &u);
        let mut v: Vec<f64> = (0..nb).map(|i| (b.deg[i] as f64 - 1.0) * j[i][0] - j[i][2]).collect();
        v.push(0.0);
        out.push((v, eps));
    }
    let u: Vec<f64> = (0..n)
        .map(|i| if i == n - 1 { 1.0 } else { 0.0 } - 1.0 / n as f64)
        .collect();
    let j = b.eval(&y, &u);
    let mut v: Vec<f64> = j.iter().map(|t| t[0]).collect();
    v.push(1.0);
    out.push((v, mean));
    if y0[n - 1] >= r * (1.0 - 1e-12) {
        let mut v: Vec<f64> = j.iter().map(|t| t[1]).collect();
        v.push(0.0);
        out.push((v, 1.0 / n as f64 + eps3));
    }
    out
}

pub fn solve(nv: usize, cons: &[(Vec<f64>, f64)]) -> (Vec<f64>, String) {
    let mut sc = vec![0.0f64; nv];
    for (a, _) in cons {
        for i in 0..nv {
            sc[i] = sc[i].max(a[i].abs());
        }
    }
    for s in sc.iter_mut() {
        if *s == 0.0 {
            *s = 1.0;
        }
    }
    sc[nv - 1] = 1.0;
    let m = cons.len();
    let (mut ii, mut jj, mut vv) = (vec![], vec![], vec![]);
    for (r, (a, _)) in cons.iter().enumerate() {
        for i in 0..nv {
            if a[i] != 0.0 {
                ii.push(r);
                jj.push(i);
                vv.push(-a[i] / sc[i]);
            }
        }
    }
    let a = CscMatrix::new_from_triplets(m, nv, ii, jj, vv);
    let b: Vec<f64> = cons.iter().map(|c| -c.1).collect();
    let mut q = vec![0.0; nv];
    q[nv - 1] = 1.0;
    let p = CscMatrix::zeros((nv, nv));
    let cones = [SupportedConeT::NonnegativeConeT(m)];
    let settings = DefaultSettingsBuilder::default()
        .verbose(false)
        .max_iter(200)
        .tol_gap_abs(1e-9)
        .tol_gap_rel(1e-9)
        .tol_feas(1e-9)
        .build()
        .unwrap();
    let mut s = DefaultSolver::new(&p, &q, &a, &b, &cones, settings).unwrap();
    s.solve();
    (
        (0..nv).map(|i| s.solution.x[i] / sc[i]).collect(),
        format!("{:?}", s.solution.status),
    )
}
