/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

@[expose] public section

/-!
# The check of a polynomial potential for four experts, for the kernel

This file uses the core library only.

The potential is `2^(-s) F(Y)` with `F` a polynomial with integer coefficients in the power sums `p₂, p₃, p₄` of four linear forms
`Y_i`. Each condition on it is that a homogeneous polynomial `G` (`form`) is nonnegative on the cone `l ≥ 0` of `ℝ⁴`. The cone is cut
in pieces (`Tree`). A piece is the set of the `x₀ v₀ + ... + x₃ v₃`, `x ≥ 0`, with `v_k` in `ℕ⁴`, and there it is enough that `G` has
nonnegative coefficients as a polynomial in `x`. One evaluation shows them all: at `x = (1, X, X^m, X^(m²))` with `X = 2^β` and
`m = d + 1`, the value of `G` is a number whose digits in base `X` are the coefficients.

The polynomial is written once, over any type with the operations (`Ops`): the integers for the check, `ℕ` for a bound of the
coefficients, the real numbers and the functions for the proof.
-/

namespace HorizonPrices.Four

/-! ## The polynomial -/

/-- What the polynomial uses of a ring. -/
structure Ops (S : Type) where
  zero : S
  one : S
  add : S → S → S
  mul : S → S → S
  smul : Int → S → S

/-- A value and its first two derivatives along a line. -/
structure Jet (S : Type) where
  v : S
  d : S
  e : S

/-- The rules for a sum and a product. -/
def jet {S : Type} (o : Ops S) : Ops (Jet S) where
  zero := ⟨o.zero, o.zero, o.zero⟩
  one := ⟨o.one, o.zero, o.zero⟩
  add a b := ⟨o.add a.v b.v, o.add a.d b.d, o.add a.e b.e⟩
  mul a b := ⟨o.mul a.v b.v, o.add (o.mul a.v b.d) (o.mul a.d b.v),
    o.add (o.add (o.mul a.v b.e) (o.mul a.e b.v)) (o.smul 2 (o.mul a.d b.d))⟩
  smul c a := ⟨o.smul c a.v, o.smul c a.d, o.smul c a.e⟩

def pow {S : Type} (o : Ops S) (x : S) : Nat → S
  | 0 => o.one
  | n + 1 => o.mul x (pow o x n)

/-- `f a₀ W + x (f a₁ (W - w) + x (f a₂ (W - 2 w) + ...))`. -/
def hor {S α : Type} (o : Ops S) (w : Nat) (x : S) (f : α → Nat → S) : List α → Nat → S
  | [], _ => o.zero
  | a :: l, W => o.add (f a W) (cond (Nat.ble w W) (o.mul x (hor o w x f l (W - w))) o.zero)

/-- `∑ x_i ^ j`. -/
def psum {S : Type} (o : Ops S) (j : Nat) : List S → S
  | [] => o.zero
  | x :: l => o.add (pow o x j) (psum o j l)

/-- `∑ g(C, W) p₂^a p₃^b p₄^c`, where `C` is the integer at the places `c`, `b`, `a` and `W = d - 2a - 3b - 4c`. -/
def poly {S : Type} (o : Ops S) (C : List (List (List Int))) (d : Nat) (g : Int → Nat → S) (Y : List S) : S :=
  hor o 4 (psum o 4 Y) (hor o 3 (psum o 3 Y) (hor o 2 (psum o 2 Y) g)) C d

/-- `∑ c_r x_r`. -/
def lin {S : Type} (o : Ops S) : List Int → List S → S
  | c :: cs, x :: xs => o.add (o.smul c x) (lin o cs xs)
  | _, _ => o.zero

/-- A certificate: the degree, `R = rn / rd`, `P = pn / pd`, the unit `2^(-s)`, the coefficients. -/
structure Cert where
  d : Nat
  rn : Nat
  rd : Nat
  pn : Nat
  pd : Nat
  s : Nat
  C : List (List (List Int))

/-- The conditions of `expertPrice_le_of_potential`: `(i)` for a set `A` of places; `(ii)`; `(iii)`. -/
inductive Kind where
  | step (A : List Nat)
  | low
  | edge

/-- The polynomial of a condition at `l`. -/
def form {S : Type} (o : Ops S) (c : Cert) (k : Kind) (l : List S) : S :=
  let σ := lin o [1, 1, 1, 1] l
  let Y := [lin o [0, -3, -2, -1] l, lin o [0, 1, -2, -1] l, lin o [0, 1, 2, -1] l, lin o [0, 1, 2, 3] l]
  let line (U : List Int) := poly (jet o) c.C c.d (fun a W => ⟨o.smul a (pow o σ W), o.zero, o.zero⟩)
    (List.zipWith (fun y u => ⟨y, o.smul u σ, o.zero⟩) Y U)
  match k with
  | .step A => o.add (o.smul (c.rn ^ 2) (poly o c.C c.d (fun a W => o.smul ((c.d - 1 - W) * a) (pow o σ W)) Y))
      (o.smul (-c.rd ^ 2) (line ([0, 1, 2, 3].map fun i => cond (A.contains i) 4 0 - A.length)).e)
  | .low => o.add (o.smul (4 * c.rd * c.pd) (poly o c.C c.d (fun a W => o.smul a (pow o σ W)) Y))
      (o.smul (2 ^ c.s) (o.mul (lin o [4 * c.rd * c.pn, 4 * c.rd * c.pn - 3 * c.rn * c.pd, 4 * c.rd * c.pn - 2 * c.rn * c.pd,
        4 * c.rd * c.pn - c.rn * c.pd] l) (pow o σ (c.d - 1))))
  | .edge => o.add (o.smul (4 * c.rd) (line [-1, -1, -1, 3]).d) (o.smul (-(2 ^ c.s * c.rn + 1)) (pow o σ c.d))

/-! ## Numbers -/

def intOps : Ops Int := ⟨.ofNat 0, .ofNat 1, Int.add, Int.mul, Int.mul⟩

/-- The operations that bound the sum of the sizes of the coefficients. -/
def bndOps : Ops Nat := ⟨0, 1, Nat.add, Nat.mul, fun c => Nat.mul c.natAbs⟩

/-! ## The pieces -/

/-- The cuts: `v_i` or `v_j` is replaced by `a v_i + b v_j`. -/
inductive Tree where
  | leaf
  | cut (i j a b : Nat) (s t : Tree)

/-- The coordinate `r` of `∑ X_k v_k`. -/
def comb (X : List Nat) (V : List (List Nat)) (r : Nat) : Nat := (List.zipWith (fun x v => x * v.getD r 0) X V).sum

/-- The coefficients on one piece are nonnegative. -/
def leafCheck (c : Cert) (k : Kind) (V : List (List Nat)) : Bool :=
  let b := form bndOps c k ([0, 1, 2, 3].map (comb [1, 1, 1, 1] V))
  let β := b.log2 + 2
  let m := c.d + 1
  let x := form intOps c k ([0, 1, 2, 3].map fun r => .ofNat (comb [1, 2 ^ β, 2 ^ (β * m), 2 ^ (β * m ^ 2)] V r))
  let h : Nat := (2 ^ (β * m ^ 3) - 1) / (2 ^ β - 1) * 2 ^ (β - 1)
  match Int.add x (.ofNat h) with
  | .ofNat y => and (Nat.ble (b + 1) (2 ^ (β - 1))) (Nat.beq (y &&& h) h)
  | .negSucc _ => false

def join (a b : Nat) (v w : List Nat) : List Nat := List.zipWith (fun x y => a * x + b * y) v w

/-- The pieces at the leaves of a tree. -/
def pieces : Tree → List (List Nat) → List (List (List Nat))
  | .leaf, V => [V]
  | .cut i j a b s t, V =>
    let u := join a b (V.getD i []) (V.getD j [])
    pieces s (V.set i u) ++ pieces t (V.set j u)

/-- The cuts are between two of the four vectors, with positive weights. -/
def Tree.ok : Tree → Bool
  | .leaf => true
  | .cut i j a b s t => and (and (and (Nat.blt i 4) (Nat.blt j 4)) (and (not (Nat.beq i j)) (and (Nat.ble 1 a) (Nat.ble 1 b))))
    (and s.ok t.ok)

/-- The whole cone, and its face `l₀ = 0` for the last condition. -/
def start : Kind → List (List Nat)
  | .edge => [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
  | _ => [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

/-- Pieces checked in one evaluation. -/
def size : Nat := 6

/-- The pieces `6 i, ..., 6 i + 5` of a condition. -/
def chunk (c : Cert) (k : Kind) (t : Tree) (i : Nat) : Bool :=
  (((pieces t (start k)).drop (size * i)).take size).all (leafCheck c k)

/-- The tree is well formed and `n` chunks cover its pieces. -/
def covers (k : Kind) (t : Tree) (n : Nat) : Bool := and t.ok (Nat.ble (pieces t (start k)).length (size * n))

/-- The check of a condition accepts. -/
def Checked (c : Cert) (k : Kind) : Prop := ∃ (t : Tree) (n : Nat), covers k t n = true ∧ ∀ i < n, chunk c k t i = true

end HorizonPrices.Four
