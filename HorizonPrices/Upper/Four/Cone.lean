/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Leaf
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The cuts of the cone

If a polynomial is nonnegative on the two pieces of a cut it is nonnegative on the piece that was cut (`good_cut`). So a condition
whose check accepts holds on the whole cone (`form_nonneg`).
-/

open Finset

namespace HorizonPrices.Four

/-- The polynomial of the condition is nonnegative on the piece. -/
def Good (c : Cert) (k : Kind) (V : List (List ℕ)) : Prop :=
  ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ form (ringOps ℝ) c k ([0, 1, 2, 3].map (combR [x 0, x 1, x 2, x 3] V))

/-- Four vectors with four coordinates. -/
def Wf (V : List (List ℕ)) : Prop := V.length = 4 ∧ ∀ v ∈ V, v.length = 4

theorem getD_join (a b r : ℕ) {v w : List ℕ} (h : v.length = w.length) :
    (join a b v w).getD r 0 = a * v.getD r 0 + b * w.getD r 0 := by
  induction v generalizing w r with
  | nil =>
    match w, h with
    | [], _ => simp [join]
  | cons x v ih =>
    match w, h with
    | y :: w, h =>
      cases r with
      | zero => simp [join]
      | succ r => simpa [join] using ih r (Nat.succ.inj h)

theorem length_join {a b : ℕ} {v w : List ℕ} (hv : v.length = 4) (hw : w.length = 4) : (join a b v w).length = 4 := by
  rw [join, List.length_zipWith, hv, hw, Nat.min_self]

theorem Wf.set {V : List (List ℕ)} (h : Wf V) {u : List ℕ} (hu : u.length = 4) (i : ℕ) : Wf (V.set i u) :=
  ⟨List.length_set.trans h.1, fun v hv => (List.mem_or_eq_of_mem_set hv).elim (h.2 v) fun e => e ▸ hu⟩

theorem Wf.getD {V : List (List ℕ)} (h : Wf V) {i : ℕ} (hi : i < 4) : (V.getD i []).length = 4 := by
  rw [← h.1] at hi
  rw [List.getD_eq_getElem _ _ hi]
  exact h.2 _ (List.getElem_mem hi)

/-- One cut. -/
theorem good_cut {c : Cert} {k : Kind} {V : List (List ℕ)} (hV : Wf V) {i j : Fin 4} (hij : i ≠ j) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (h1 : Good c k (V.set i (join a b (V.getD i []) (V.getD j []))))
    (h2 : Good c k (V.set j (join a b (V.getD i []) (V.getD j [])))) : Good c k V := fun x hx => by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hu := fun r => getD_join a b r ((hV.getD i.2).trans (hV.getD j.2).symm)
  set u := join a b (V.getD i []) (V.getD j []) with hudef
  clear_value u
  obtain ⟨hl, -⟩ := hV
  match V, hl with
  | [v₀, v₁, v₂, v₃], _ =>
    rcases le_total (b * x i) (a * x j) with h | h
    · have h3 := h1 (Function.update (Function.update x i (x i / a)) j (x j - b * (x i / a))) fun m => by
        have h4 : (b : ℝ) * (x i / a) ≤ x j := by
          rw [← mul_div_assoc, div_le_iff₀ ha']
          linarith
        rcases eq_or_ne m j with rfl | hm
        · rw [Function.update_self]
          linarith
        rw [Function.update_of_ne hm]
        rcases eq_or_ne m i with rfl | hm'
        · rw [Function.update_self]
          exact div_nonneg (hx _) ha'.le
        · rw [Function.update_of_ne hm']
          exact hx m
      refine h3.trans_eq (congrArg _ (List.map_congr_left fun r _ => ?_))
      have hur := congrArg (Nat.cast (R := ℝ)) (hu r)
      push_cast at hur
      fin_cases i <;> fin_cases j <;> simp [combR, Function.update] at hij hur ⊢ <;> rw [hur] <;> field_simp <;> ring
    · have h3 := h2 (Function.update (Function.update x j (x j / b)) i (x i - a * (x j / b))) fun m => by
        have h4 : (a : ℝ) * (x j / b) ≤ x i := by
          rw [← mul_div_assoc, div_le_iff₀ hb']
          linarith
        rcases eq_or_ne m i with rfl | hm
        · rw [Function.update_self]
          linarith
        rw [Function.update_of_ne hm]
        rcases eq_or_ne m j with rfl | hm'
        · rw [Function.update_self]
          exact div_nonneg (hx _) hb'.le
        · rw [Function.update_of_ne hm']
          exact hx m
      refine h3.trans_eq (congrArg _ (List.map_congr_left fun r _ => ?_))
      have hur := congrArg (Nat.cast (R := ℝ)) (hu r)
      push_cast at hur
      fin_cases i <;> fin_cases j <;> simp [combR, Function.update] at hij hur ⊢ <;> rw [hur] <;> field_simp <;> ring

theorem good_of_pieces {c : Cert} {k : Kind} {t : Tree} (ht : t.ok = true) {V : List (List ℕ)} (hV : Wf V)
    (h : ∀ V' ∈ pieces t V, Good c k V') : Good c k V := by
  induction t generalizing V with
  | leaf => exact h V (List.mem_singleton.2 rfl)
  | cut i j a b s t hs ht' =>
    simp only [Tree.ok, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Bool.not_eq_true'] at ht
    obtain ⟨⟨⟨hi, hj⟩, hij, ha, hb⟩, ok1, ok2⟩ := ht
    have hu := length_join (a := a) (b := b) (hV.getD hi) (hV.getD hj)
    exact good_cut (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hV
      (fun e => (Nat.ne_of_beq_eq_false hij) (congrArg Fin.val e)) ha hb
      (hs ok1 (hV.set hu i) fun V' h' => h V' (List.mem_append_left _ h'))
      (ht' ok2 (hV.set hu j) fun V' h' => h V' (List.mem_append_right _ h'))

theorem wf_start (k : Kind) : Wf (start k) := by
  cases k <;> exact ⟨rfl, by simp [start]⟩

/-- **A condition that the check accepts** holds for `l ≥ 0`, the last one for `l₀ = 0`. -/
theorem form_nonneg {c : Cert} (hd : 1 ≤ c.d) {k : Kind} (h : Checked c k) {l : Fin 4 → ℝ} (hl : ∀ i, 0 ≤ l i)
    (h0 : k = .edge → l 0 = 0) : 0 ≤ form (ringOps ℝ) c k [l 0, l 1, l 2, l 3] := by
  obtain ⟨t, n, hc, hn⟩ := h
  simp only [covers, Bool.and_eq_true, Nat.ble_eq] at hc
  have h1 : Good c k (start k) := good_of_pieces hc.1 (wf_start k) fun V' hV' => by
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hV'
    have hs : 0 < size := by decide
    have h2 := hn (p / size) (Nat.div_lt_of_lt_mul (hp.trans_le hc.2))
    refine fun x hx => leaf_spec hd (List.all_eq_true.1 h2 _ (List.mem_of_getElem? (i := p % size) ?_)) hx
    rw [List.getElem?_take, ite_eq_left (Nat.mod_lt p hs), List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem hp]
  refine (h1 l hl).trans_eq (congrArg _ ?_)
  cases k with
  | edge => simp [start, combR, h0 rfl]
  | _ => simp [start, combR]

end HorizonPrices.Four
