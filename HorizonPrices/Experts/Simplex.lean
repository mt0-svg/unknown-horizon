/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Value
public import UnknownHorizon.General.Simplex

@[expose] public section

/-!
# The gain of the simplex with `k` vertices, and the value on two leaders

The reference point is the barycentre. `lead i` is the loss `-2` on the expert `i` and `0` on the others. Losses that differ
by a constant have the same value, and the value is invariant under the permutations of the experts. With convexity:

* the value is least at `0` (`value_zero_le`);
* `V(a lead i + b lead j, W) ≥ V((a - b / (k - 1)) lead i, W)` (`value_two_ge`): the mean over the `j ≠ i`.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset UnknownHorizon

namespace HorizonPrices

variable {k : ℕ}

/-! ## The gain -/

/-- `H(S) = mean S - min S`: the gain of the simplex, seen from its barycentre. -/
noncomputable def expGain (k : ℕ) : (Fin k → ℝ) → ℝ :=
  bodyGain (costPairing k) (stdSimplex ℝ (Fin k)) fun _ => 1 / k

/-- `N(S) = (max S - min S) / 2`. -/
noncomputable def expRange (k : ℕ) : (Fin k → ℝ) → ℝ := halfRange (costPairing k) (stdSimplex ℝ (Fin k))

/-- The loss `-2` on the expert `i`, `0` on the others. -/
noncomputable def lead (i : Fin k) : Fin k → ℝ := Pi.single i (-2)

section

variable [NeZero k]

theorem k_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)

theorem bary_mem : (fun _ => 1 / k : Fin k → ℝ) ∈ stdSimplex ℝ (Fin k) := by
  have := k_pos (k := k)
  exact ⟨fun i => by positivity, by simp [this.ne']⟩

theorem gain_experts : Gain (expGain k) (expRange k) := gain_body boundedOn_simplex bary_mem

theorem expGain_eq (S : Fin k → ℝ) : expGain k S = (∑ i, S i) / k - ⨅ i, S i := by
  rw [expGain, bodyGain, infOn_simplex]
  simp only [costPairing_single]
  congr 1
  simp only [costPairing, LinearMap.mk₂_apply, ← mul_sum]
  ring

theorem expGain_const (a : ℝ) : expGain k (fun _ => a) = 0 := by
  rw [expGain_eq, ciInf_const]
  simp [k_pos.ne', mul_div_cancel_left₀]

theorem expGain_perm (σ : Equiv.Perm (Fin k)) (S : Fin k → ℝ) : expGain k (fun i => S (σ i)) = expGain k S := by
  rw [expGain_eq, expGain_eq, Equiv.sum_comp σ S, Equiv.iInf_comp (g := S) σ]

theorem expRange_perm (σ : Equiv.Perm (Fin k)) (S : Fin k → ℝ) : expRange k (fun i => S (σ i)) = expRange k S := by
  have h1 := gain_experts.pair fun i => S (σ i)
  have h2 := gain_experts.pair S
  have h3 := expGain_perm σ S
  have h4 : expGain k (-fun i => S (σ i)) = expGain k (-S) := expGain_perm σ (-S)
  linarith

theorem iInf_eq_of {S : Fin k → ℝ} {a : ℝ} (h : ∀ j, a ≤ S j) {i : Fin k} (hi : S i = a) : ⨅ j, S j = a :=
  le_antisymm (hi ▸ ciInf_le (Set.finite_range S).bddBelow i) (le_ciInf h)

theorem expRange_eq_one {S : Fin k → ℝ} (h1 : ∀ j, -2 ≤ S j) (h2 : ∀ j, S j ≤ 0) {i j : Fin k} (hi : S i = -2)
    (hj : S j = 0) : expRange k S = 1 := by
  have h3 := gain_experts.pair S
  have h4 : ⨅ l, (-S) l = 0 := iInf_eq_of (fun l => by simpa using h2 l) (i := j) (by simp [hj])
  rw [expGain_eq, expGain_eq, iInf_eq_of h1 hi, h4] at h3
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div] at h3
  linarith

theorem expRange_lead {i j : Fin k} (hij : i ≠ j) : expRange k (lead i) = 1 := by
  refine expRange_eq_one (i := i) (j := j) (fun l => ?_) (fun l => ?_) (by simp [lead]) (by simp [lead, hij.symm]) <;>
    · rcases eq_or_ne l i with rfl | h
      · simp [lead]
      · simp [lead, h]

theorem expRange_pair {i j l : Fin k} (hij : i ≠ j) (hil : l ≠ i) (hjl : l ≠ j) : expRange k (lead i + lead j) = 1 := by
  refine expRange_eq_one (i := i) (j := l) (fun n => ?_) (fun n => ?_) (by simp [lead, hij])
    (by simp [lead, hil, hjl]) <;>
    · rcases eq_or_ne n i with rfl | h
      · simp [lead, hij]
      · rcases eq_or_ne n j with rfl | h'
        · simp [lead, h]
        · simp [lead, h, h']

theorem expGain_lead (i : Fin k) : expGain k (lead i) = 2 * (k - 1) / k := by
  have hk := k_pos (k := k)
  rw [expGain_eq, iInf_eq_of (a := -2) (i := i) (fun j => ?_) (by simp [lead])]
  · simp only [lead, sum_pi_single', mem_univ, if_true]
    field_simp
    ring
  · rcases eq_or_ne j i with rfl | h
    · simp [lead]
    · simp [lead, h]

/-! ## The value -/

section

variable {C : ℝ} (hC : 0 ≤ C) (hT : TreeBound (expGain k) (expRange k) C)
include hC hT

theorem value_perm_le (σ : Equiv.Perm (Fin k)) (S : Fin k → ℝ) {W : ℝ} (hW : 0 ≤ W) :
    homValue (expGain k) (expRange k) C (fun i => S (σ i)) W ≤ homValue (expGain k) (expRange k) C S W := by
  have h := homValue_map_le gain_experts hC hT (LinearMap.funLeft ℝ ℝ (⇑σ.symm)).toAddMonoidHom (expGain_perm σ.symm)
    (expRange_perm σ.symm) (fun i => S (σ i)) hW
  have e : (LinearMap.funLeft ℝ ℝ (⇑σ.symm)).toAddMonoidHom (fun i => S (σ i)) = S := by
    funext i
    simp [LinearMap.funLeft_apply]
  rwa [e] at h

/-- Losses that differ by a constant have the same value. -/
theorem value_le_of_const {S S' : Fin k → ℝ} (a : ℝ) (h : ∀ i, S i - S' i = a) {W : ℝ} (hW : 0 ≤ W) :
    homValue (expGain k) (expRange k) C S W ≤ homValue (expGain k) (expRange k) C S' W := by
  have h1 := homValue_lip gain_experts hC hT S S' hW
  rwa [show S - S' = fun _ => a from funext h, expGain_const, add_zero] at h1

/-- The value is least at `0`: the mean over the cyclic permutations. -/
theorem value_zero_le (S : Fin k → ℝ) {W : ℝ} (hW : 0 ≤ W) :
    homValue (expGain k) (expRange k) C 0 W ≤ homValue (expGain k) (expRange k) C S W := by
  have hk := k_pos (k := k)
  have h1 := (homValue_convex gain_experts hC hT hW).map_sum_le (t := univ) (w := fun _ : Fin k => 1 / (k : ℝ))
    (p := fun i j => S (j + i)) (fun _ _ => by positivity) (by simp [hk.ne']) fun _ _ => Set.mem_univ _
  refine (value_le_of_const hC hT (-(1 / k * ∑ i, S i)) (fun j => ?_) hW).trans (h1.trans ?_)
  · rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, Pi.zero_apply, zero_sub]
    exact congrArg (fun x => -(1 / (k : ℝ) * x)) (Equiv.sum_comp (Equiv.addLeft j) S)
  · refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (value_perm_le hC hT (Equiv.addRight i) S hW) (by positivity : (0 : ℝ) ≤ 1 / k)).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Two leaders, against the first alone: the mean over the place of the second. -/
theorem value_two_ge {i j : Fin k} (hij : i ≠ j) (a b : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    homValue (expGain k) (expRange k) C ((a - b / (k - 1)) • lead i) W
      ≤ homValue (expGain k) (expRange k) C (a • lead i + b • lead j) W := by
  have hcard : ((univ.erase i).card : ℝ) = k - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne k))]
  have hk1 : (0 : ℝ) < k - 1 := by
    rw [← hcard]
    exact_mod_cast Finset.card_pos.2 ⟨j, mem_erase.2 ⟨hij.symm, mem_univ j⟩⟩
  have h1 := (homValue_convex gain_experts hC hT hW).map_sum_le (t := univ.erase i) (w := fun _ : Fin k => 1 / ((k : ℝ) - 1))
    (p := fun l => a • lead i + b • lead l) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, hcard]; field_simp) fun _ _ => Set.mem_univ _
  refine (value_le_of_const hC hT (2 * b / (k - 1)) (fun n => ?_) hW).trans (h1.trans ?_)
  · rw [Finset.sum_apply]
    have h2 : ∑ l ∈ univ.erase i, lead l n = -2 - lead i n := by
      rw [sum_erase_eq_sub (mem_univ i)]
      simp [lead, Pi.single_apply]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_sum, sum_add_distrib, h2, sum_const, nsmul_eq_mul, hcard]
    field_simp
    ring
  · refine (sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (?_ :
      _ ≤ homValue (expGain k) (expRange k) C (a • lead i + b • lead j) W)
      (by positivity : (0 : ℝ) ≤ 1 / (k - 1))).trans (le_of_eq ?_)
    · refine le_trans (le_of_eq ?_) (value_perm_le hC hT (Equiv.swap j l) _ hW)
      congr 1
      funext n
      have h3 : Equiv.swap j l i = i := Equiv.swap_apply_of_ne_of_ne hij (mem_erase.1 hl).1.symm
      have h4 : (Equiv.swap j l n = i) = (n = i) := by rw [Equiv.swap_apply_eq_iff, h3]
      have h5 : (Equiv.swap j l n = j) = (n = l) := by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      simp only [lead, Pi.add_apply, Pi.smul_apply, Pi.single_apply, h4, h5]
    · rw [sum_const, nsmul_eq_mul, hcard]
      field_simp

end

end

end HorizonPrices
