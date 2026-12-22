// Writes a certificate for four experts (NAME.txt and NAME.tree) as Lean data for the check of HorizonPrices/Upper/Four/Check.lean:
// Cert.lean, the integers of the polynomial as lists C[e4][e3][e2]; one file for each inequality, with its tree and the evaluation of its check,
// SIZE pieces in one theorem. Nothing rests on this program.
// Usage: lean NAME.txt NAME.tree OUTDIR
const SIZE: usize = 6; // `size` of Check.lean
fn tree(s: &[u8], p: &mut usize, dp: usize) -> String {
    if s[*p] == b'.' {
        *p += 1;
        return ".leaf".into();
    }
    assert!(s[*p] == b'(');
    let e = *p + s[*p..].iter().position(|&c| c == b')').unwrap();
    let (i, j) = (s[*p + 1] - b'0', s[*p + 2] - b'0');
    let a: i32 = std::str::from_utf8(&s[*p + 3..e]).unwrap().parse().unwrap();
    *p = e + 1;
    let l = tree(s, p, dp + 1);
    let r = tree(s, p, dp + 1);
    let nl = if l.len() + r.len() > 90 {
        format!("\n{}", " ".repeat(2 + dp))
    } else {
        " ".into()
    };
    format!(
        "(.cut {i} {j} {} {}{nl}{l}{nl}{r})",
        1u64 << a.max(0),
        1u64 << (-a).max(0)
    )
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t = std::fs::read_to_string(&a[1]).unwrap();
    let mut l = t.lines();
    let h: Vec<u64> = l
        .next()
        .unwrap()
        .split_whitespace()
        .map(|x| x.parse().unwrap())
        .collect();
    assert!(h[0] == 4 && h.len() == 8);
    let base = a[1].rsplit('/').next().unwrap().trim_end_matches(".txt");
    let d = h[1] as usize;
    let c: Vec<(Vec<usize>, String)> = l
        .filter(|x| !x.trim().is_empty())
        .map(|x| {
            let w: Vec<&str> = x.split_whitespace().collect();
            (w[..3].iter().map(|x| x.parse().unwrap()).collect(), w[3].into())
        })
        .collect();
    let get = |e: [usize; 3]| c.iter().find(|x| x.0 == e).map_or("0".to_string(), |x| x.1.clone());
    let rows: Vec<String> = (0..=d / 4)
        .map(|e4| {
            let r: Vec<String> = (0..=(d - 4 * e4) / 3)
                .map(|e3| {
                    let r: Vec<String> = (0..=(d - 4 * e4 - 3 * e3) / 2).map(|e2| get([e2, e3, e4])).collect();
                    format!("[{}]", r.join(", "))
                })
                .collect();
            format!("[{}]", r.join(",\n      "))
        })
        .collect();
    let head = format!("Written by `code/polynomial/src/lean.rs` from `code/polynomial/{base}");
    std::fs::write(format!("{}/Cert.lean", a[3]), format!("/-\nCopyright (c) 2026 mt0-svg. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: mt0-svg\n-/\nmodule\n\npublic import HorizonPrices.Upper.Four.Check\n\n@[expose] public section\n\n/-!\n# The polynomial of the bound {}/{} for four experts\n\n{head}.txt`.\n-/\n\nnamespace HorizonPrices.Four\n\n/-- Degree {d}, `R = {}/{}`. The integer at the places `c`, `b`, `a` is the coefficient of `p₂^a p₃^b p₄^c`. -/\ndef cert : Cert where\n  d := {d}\n  rn := {}\n  rd := {}\n  pn := {}\n  pd := {}\n  s := {}\n  C := [\n    {}]\n\nend HorizonPrices.Four\n", h[4], h[5], h[2], h[3], h[2], h[3], h[4], h[5], h[6], rows.join(",\n    "))).unwrap();
    for line in std::fs::read_to_string(&a[2]).unwrap().lines() {
        let b = line.as_bytes();
        let mut p = b.iter().position(|&c| c == b'(' || c == b'.').unwrap();
        let name = line[..p].trim();
        let leaves = b[p..].iter().filter(|&&c| c == b'.').count();
        let body = tree(b, &mut p, 0);
        assert!(p == b.len());
        let (kind, tag, what) = if name == "q" {
            (
                ".step []".to_string(),
                "StepNone".to_string(),
                "(i) for the empty set".to_string(),
            )
        } else if let Some(s) = name.strip_prefix("Q, A = {") {
            let v: Vec<u32> = s
                .trim_end_matches('}')
                .split(',')
                .map(|x| x.parse::<u32>().unwrap() - 1)
                .collect();
            (
                format!(".step {v:?}"),
                format!("Step{}", v.iter().map(|x| x.to_string()).collect::<String>()),
                format!("(i) for the places {v:?}"),
            )
        } else if name == "E" {
            (".low".into(), "Low".into(), "(ii)".into())
        } else {
            (".edge".into(), "Edge".into(), "(iii)".into())
        };
        let n = leaves.div_ceil(SIZE);
        let low = format!("{}{}", tag[..1].to_lowercase(), &tag[1..]);
        let mut o = format!("/-\nCopyright (c) 2026 mt0-svg. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: mt0-svg\n-/\nmodule\n\npublic import HorizonPrices.Upper.Four.Cert\n\n@[expose] public section\n\n/-!\n# Condition {what} of the certificate for four experts\n\n{head}.tree`: {leaves} pieces.\nThe proof is the evaluation of the check by the kernel.\n-/\n\n-- one evaluation after the other, for the memory\nset_option Elab.async false\n\nnamespace HorizonPrices.Four\n\ndef {low}Tree : Tree :=\n  {body}\n\n");
        for i in 0..n {
            o += &format!("theorem {low}_{i} : chunk cert ({kind}) {low}Tree {i} = true := by decide +kernel\n\n");
        }
        o += &format!("theorem {low} : Checked cert ({kind}) :=\n  ⟨{low}Tree, {n}, by decide +kernel, fun\n");
        for i in 0..n {
            o += &format!("    | {i}, _ => {low}_{i}\n");
        }
        o += &format!("    | _ + {n}, h => absurd h (by omega)⟩\n\nend HorizonPrices.Four\n");
        std::fs::write(format!("{}/{tag}.lean", a[3]), o).unwrap();
    }
}
