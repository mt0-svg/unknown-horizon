/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Check
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The polynomial over two types

A relation with a degree that the operations respect (`Rel`) holds between the values of `poly` and `form` on two types, once it
holds between the variables (`Rel.poly`, `Rel.form`). Every property of the polynomial used in the proof is such a relation: its
value at a point, its degree, a bound of its coefficients, its derivatives.
-/

namespace HorizonPrices.Four

variable {S T : Type}

/-- The operations respect `R`; the natural number is a degree. -/
structure Rel (o : Ops S) (o' : Ops T) (R : ℕ → S → T → Prop) : Prop where
  zero : ∀ n, R n o.zero o'.zero
  one : R 0 o.one o'.one
  add : ∀ {n x x' y y'}, R n x x' → R n y y' → R n (o.add x y) (o'.add x' y')
  mul : ∀ {m n x x' y y'}, R m x x' → R n y y' → R (m + n) (o.mul x y) (o'.mul x' y')
  smul : ∀ (c : ℤ) {n x x'}, R n x x' → R n (o.smul c x) (o'.smul c x')

/-- A relation on the three entries. -/
def JetRel (R : ℕ → S → T → Prop) (n : ℕ) (a : Jet S) (b : Jet T) : Prop := R n a.v b.v ∧ R n a.d b.d ∧ R n a.e b.e

namespace Rel

variable {o : Ops S} {o' : Ops T} {R : ℕ → S → T → Prop} (h : Rel o o' R)
include h

theorem jet : Rel (jet o) (jet o') (JetRel R) where
  zero n := ⟨h.zero n, h.zero n, h.zero n⟩
  one := ⟨h.one, h.zero 0, h.zero 0⟩
  add a b := ⟨h.add a.1 b.1, h.add a.2.1 b.2.1, h.add a.2.2 b.2.2⟩
  mul a b := ⟨h.mul a.1 b.1, h.add (h.mul a.1 b.2.1) (h.mul a.2.1 b.1),
    h.add (h.add (h.mul a.1 b.2.2) (h.mul a.2.2 b.1)) (h.smul 2 (h.mul a.2.1 b.2.1))⟩
  smul c _ _ _ a := ⟨h.smul c a.1, h.smul c a.2.1, h.smul c a.2.2⟩

theorem pow {x : S} {x' : T} (hx : R 1 x x') (n : ℕ) : R n (pow o x n) (pow o' x' n) := by
  induction n with
  | zero => exact h.one
  | succ n ih =>
    have e := h.mul hx ih
    rw [Nat.add_comm 1 n] at e
    exact e

theorem hor {α : Type} {w : ℕ} {x : S} {x' : T} (hx : R w x x') {f : α → ℕ → S} {f' : α → ℕ → T}
    (hf : ∀ a W, R W (f a W) (f' a W)) (l : List α) (W : ℕ) : R W (hor o w x f l W) (hor o' w x' f' l W) := by
  induction l generalizing W with
  | nil => exact h.zero W
  | cons a l ih =>
    refine h.add (hf a W) ?_
    cases hw : Nat.ble w W with
    | false => exact h.zero W
    | true =>
      have e := h.mul hx (ih (W - w))
      rwa [Nat.add_sub_cancel' (Nat.le_of_ble_eq_true hw)] at e

theorem psum {Y : List S} {Y' : List T} (hY : List.Forall₂ (R 1) Y Y') (j : ℕ) : R j (psum o j Y) (psum o' j Y') := by
  induction hY with
  | nil => exact h.zero j
  | cons hx _ ih => exact h.add (h.pow hx j) ih

theorem poly {Y : List S} {Y' : List T} (hY : List.Forall₂ (R 1) Y Y') {g : ℤ → ℕ → S} {g' : ℤ → ℕ → T}
    (hg : ∀ a W, R W (g a W) (g' a W)) (C : List (List (List ℤ))) (d : ℕ) : R d (poly o C d g Y) (poly o' C d g' Y') :=
  h.hor (h.psum hY 4) (h.hor (h.psum hY 3) (h.hor (h.psum hY 2) hg)) C d

theorem lin {l : List S} {l' : List T} (hl : List.Forall₂ (R 1) l l') (c : List ℤ) : R 1 (lin o c l) (lin o' c l') := by
  induction hl generalizing c with
  | nil => cases c <;> exact h.zero 1
  | cons hx _ ih =>
    cases c with
    | nil => exact h.zero 1
    | cons c cs => exact h.add (h.smul c hx) (ih cs)

theorem form {c : Cert} (hd : 1 ≤ c.d) (k : Kind) {l : List S} {l' : List T} (hl : List.Forall₂ (R 1) l l') :
    R c.d (form o c k l) (form o' c k l') := by
  have hσ := h.lin hl [1, 1, 1, 1]
  have hY : List.Forall₂ (R 1) [Four.lin o [0, -3, -2, -1] l, Four.lin o [0, 1, -2, -1] l, Four.lin o [0, 1, 2, -1] l,
      Four.lin o [0, 1, 2, 3] l] [Four.lin o' [0, -3, -2, -1] l', Four.lin o' [0, 1, -2, -1] l', Four.lin o' [0, 1, 2, -1] l',
      Four.lin o' [0, 1, 2, 3] l'] := .cons (h.lin hl _) (.cons (h.lin hl _) (.cons (h.lin hl _) (.cons (h.lin hl _) .nil)))
  have hline : ∀ {Y : List S} {Y' : List T}, List.Forall₂ (R 1) Y Y' → ∀ U : List ℤ, List.Forall₂ (JetRel R 1)
      (List.zipWith (fun y u => (⟨y, o.smul u (Four.lin o [1, 1, 1, 1] l), o.zero⟩ : Jet S)) Y U)
      (List.zipWith (fun y u => (⟨y, o'.smul u (Four.lin o' [1, 1, 1, 1] l'), o'.zero⟩ : Jet T)) Y' U) := fun hY U => by
    induction hY generalizing U with
    | nil => exact .nil
    | cons hy _ ih =>
      cases U with
      | nil => exact .nil
      | cons u U => exact .cons ⟨hy, h.smul u hσ, h.zero 1⟩ (ih U)
  have hg : ∀ (a : ℤ) (W : ℕ), JetRel R W ⟨o.smul a (Four.pow o (Four.lin o [1, 1, 1, 1] l) W), o.zero, o.zero⟩
      ⟨o'.smul a (Four.pow o' (Four.lin o' [1, 1, 1, 1] l') W), o'.zero, o'.zero⟩ := fun a W =>
    ⟨h.smul a (h.pow hσ W), h.zero W, h.zero W⟩
  cases k with
  | step A =>
    exact h.add (h.smul _ (h.poly hY (fun a W => h.smul _ (h.pow hσ W)) _ _)) (h.smul _ (h.jet.poly (hline hY _) hg _ _).2.2)
  | low =>
    have e := h.mul (h.lin hl [4 * c.rd * c.pn, 4 * c.rd * c.pn - 3 * c.rn * c.pd, 4 * c.rd * c.pn - 2 * c.rn * c.pd,
      4 * c.rd * c.pn - c.rn * c.pd]) (h.pow hσ (c.d - 1))
    rw [Nat.add_sub_cancel' hd] at e
    exact h.add (h.smul _ (h.poly hY (fun a W => h.smul _ (h.pow hσ W)) _ _)) (h.smul _ e)
  | edge => exact h.add (h.smul _ (h.jet.poly (hline hY _) hg _ _).2.1) (h.smul _ (h.pow hσ _))

end Rel

/-! ## Commutative rings -/

/-- The operations of a commutative ring. -/
def ringOps (S : Type) [CommRing S] : Ops S := ⟨0, 1, (· + ·), (· * ·), fun c x => c * x⟩

/-- A morphism of rings. -/
theorem Rel.ofHom [CommRing S] [CommRing T] (φ : S →+* T) : Rel (ringOps S) (ringOps T) fun _ x y => φ x = y where
  zero _ := map_zero φ
  one := map_one φ
  add h h' := (map_add φ _ _).trans (congrArg₂ _ h h')
  mul h h' := (map_mul φ _ _).trans (congrArg₂ _ h h')
  smul c _ _ _ h := (map_mul φ _ _).trans (congrArg₂ _ (map_intCast φ c) h)

/-- The derivatives along the line for a direction multiplied by `c`. -/
theorem Rel.scale [CommRing S] (c : S) :
    Rel (Four.jet (ringOps S)) (Four.jet (ringOps S)) fun _ x y => y = ⟨x.v, c * x.d, c ^ 2 * x.e⟩ where
  zero _ := by simp [Four.jet, ringOps]
  one := by simp [Four.jet, ringOps]
  add h h' := by subst h h'; simp only [Four.jet, ringOps, Jet.mk.injEq]; refine ⟨trivial, ?_, ?_⟩ <;> ring
  mul h h' := by subst h h'; simp only [Four.jet, ringOps, Jet.mk.injEq]; refine ⟨trivial, ?_, ?_⟩ <;> ring
  smul c _ _ _ h := by subst h; simp only [Four.jet, ringOps, Jet.mk.injEq]; refine ⟨trivial, ?_, ?_⟩ <;> ring

/-- The polynomial is symmetric. -/
theorem poly_perm {o : Ops S} (ho : ∀ a b c, o.add a (o.add b c) = o.add b (o.add a c)) (C : List (List (List ℤ))) (d : ℕ)
    (g : ℤ → ℕ → S) {Y Y' : List S} (h : Y.Perm Y') : poly o C d g Y = poly o C d g Y' := by
  have e : ∀ j, psum o j Y = psum o j Y' := fun j => by
    induction h with
    | nil => rfl
    | cons x _ ih => rw [psum, psum, ih]
    | swap x y l => exact ho _ _ _
    | trans _ _ h1 h2 => exact h1.trans h2
  rw [poly, poly, e, e, e]

end HorizonPrices.Four
