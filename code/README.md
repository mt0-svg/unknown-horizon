# The programs

## Four and five experts

The bounds of Theorem 13.1 of the paper rest on data that programs found: an adversary for four experts, one for five, and a polynomial. The Lean files of these data are part of the package, and the kernel evaluates their checks, so the proofs trust none of the programs.

```sh
code/certificates.sh            # write the Lean files of the data again and compare them with those of the package
code/certificates.sh --write    # the same, and put the new files into the package
```

| Data | Lean files under `HorizonPrices/` | Bound |
| --- | --- | --- |
| `flows/flow4.txt` | `Experts/Flow/Cert4.lean` | the price of four experts is above 0.99 |
| `flows/flow5.txt` | `Experts/Flow/Cert5.lean` | the price of five experts is above 1.065 |
| `polynomial/four.txt`, `polynomial/four.tree` | `Upper/Four/Cert.lean`, `Step*.lean`, `Low.lean`, `Edge.lean` | the price of four experts is below 1 |

### Adversaries (Section 13)

`flows/search.rs` finds the flow of an adversary over one period, with integer masses, by a search in floating-point arithmetic. `flows/intervals.rs` turns it into one whose moves all take half of the mass, and writes the moving states as intervals of positions. The two files were found by

```sh
cargo build --release --locked --manifest-path code/Cargo.toml
code/target/release/flow-search 4 25 21 0.97 1.0 28 1e-6 flow4.txt
code/target/release/flow-search 5 12 15 1.0 1.09 28 1e-6 flow5.txt
```

### Polynomial (Section 14)

`polynomial/src/search.rs` finds a polynomial by a linear program in floating-point arithmetic, with the conditions of Theorem 12.1 asked at finitely many points. `polynomial/src/check.rs` checks it in integer arithmetic and returns the points where it fails, which are added to the program. `polynomial/src/trees.rs` finds the ten trees that cut the cone, and `polynomial/src/lean.rs` writes the Lean files. The polynomial was found by

```sh
code/polynomial/search.sh four.txt
```

The searches use floating-point arithmetic, so another machine may find other data. Any data that pass the checks give the bounds.

## Table 1 and Figure 1

`table/table.gp` computes the numbers of Table 1 and the points of Figure 1 (PARI/GP), and `table/figure.sh` writes the points in the form that the paper reads.

```sh
gp -q code/table/table.gp > code/table/table.out
code/table/figure.sh code/table/table.out > paper/sec-01-data.tex
```
