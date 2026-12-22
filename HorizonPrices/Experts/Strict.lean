/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Simplex
public import UnknownHorizon.Prices

@[expose] public section

/-!
# Four experts and more: the price is above `γ (k - 1) / k`

Let `C = 2 γ (k - 1) / k + 1/25000` bound the trees, and `q = -V(0, 1)`. On a ray `s ↦ s lead i` the value is at least
`q m(s)`, up to `s / 25000` (`leaf_ge`). Start at `(lead i + lead j) / 20` with the clock at `1` and move along `lead j`:
to the multiples `1/3` or `5/3` of the start, then from `5/3` to `1/3` or `3`. The leaves have one leader ahead of the
second, their values are bounded by `value_two_ge`, and the mean is above `q m(1/20)`. This contradicts `chord_nonpos`:
the pair `lead i + lead j` has `N = 1`.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter UnknownHorizon

namespace HorizonPrices

variable {k : ℕ}

/-- The value at a leaf `a lead i + b lead j` with the clock at `1 + x`, for `lo ≤ a - b / (k - 1) ≤ hi`. -/
theorem leaf_ge [NeZero k] {η : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ gamma * (2 * (k - 1) / k) + η)
    (hT : TreeBound (expGain k) (expRange k) (gamma * (2 * (k - 1) / k) + η)) {i j : Fin k} (hij : i ≠ j)
    {a b x lo hi : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ lo) (h1 : lo ≤ a - b / (k - 1)) (h2 : a - b / (k - 1) ≤ hi) (h3 : hi ≤ 1) :
    -homValue (expGain k) (expRange k) (gamma * (2 * (k - 1) / k) + η) 0 1
        * (-(1 + x / 2) + lo ^ 2 / (2 * (1 + x / 2))) - η * hi
      ≤ homValue (expGain k) (expRange k) (gamma * (2 * (k - 1) / k) + η) (a • lead i + b • lead j) (1 + x) := by
  have hγ := gamma_pos
  have hγ1 := one_lt_gamma
  refine le_trans ?_ (value_two_ge hC hT hij a b (by linarith : 0 ≤ 1 + x))
  set s := a - b / (k - 1) with hs
  have hs0 : 0 ≤ s := h0.trans h1
  have hq := homValue_zero_nonpos (H := expGain k) (N := expRange k) hC hT
  have hr1 : 1 ≤ √(1 + x) := one_le_sqrt.2 (by linarith)
  have hr0 : 0 < √(1 + x) := by linarith
  have hr2 : √(1 + x) ≤ 1 + x / 2 := by
    rw [sqrt_le_left (by linarith)]
    linarith [sq_nonneg (x / 2)]
  have hN : expRange k (s • lead i) = s := by
    rw [gain_experts.N_smul, expRange_lead hij, mul_one, abs_of_nonneg hs0]
  have h4 := ray_bound gain_experts hC hT hγ (by linarith [gamma_sq_lt]) (s • lead i) (by linarith : 0 < 1 + x)
    (by rw [hN]; nlinarith)
  rw [hN, gain_experts.smul _ _ hs0, expGain_lead, m_gamma, mul_zero, sub_zero] at h4
  have h5 : (gamma - (gamma * (2 * (k - 1) / k) + η)) / gamma * s + (s * (2 * (k - 1) / k) - s) = -(η / gamma * s) := by
    field_simp
    ring
  have h6 : η / gamma * s ≤ η * hi := by
    refine mul_le_mul ?_ h2 hs0 hη
    exact div_le_self hη hγ1.le
  have h7 : -(1 + x / 2) + lo ^ 2 / (2 * (1 + x / 2)) ≤ pot s (1 + x) := by
    refine le_trans ?_ (le_pot s (by linarith : 0 < 1 + x))
    have h8 : lo ^ 2 / (2 * (1 + x / 2)) ≤ s ^ 2 / (2 * √(1 + x)) := by gcongr
    linarith
  have h9 := mul_le_mul_of_nonneg_left h7 (neg_nonneg.2 hq)
  linarith

/-- **No tree bound at `2 γ (k - 1) / k + 1/25000`.** -/
theorem not_treeBound (hk : 4 ≤ k) :
    ¬ TreeBound (expGain k) (expRange k) (gamma * (2 * (k - 1) / k) + 1 / 25000) := fun hT => by
  have : NeZero k := ⟨by omega⟩
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hγ := gamma_pos
  have hH : 3 / 2 ≤ 2 * ((k : ℝ) - 1) / k := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hC : 0 ≤ gamma * (2 * ((k : ℝ) - 1) / k) + 1 / 25000 := by positivity
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hli : l ≠ i := by simp [i, l]
  have hlj : l ≠ j := by simp [j, l]
  have hmin := fun S => value_zero_le hC hT S zero_le_one
  -- `q` is not small
  have hq := le_neg_value gain_experts hC hT hmin (expRange_lead hij) (b := 7 / 5) (by norm_num) (by norm_num)
  rw [expGain_lead] at hq
  -- the leaves
  have hk3 : 0 < (k : ℝ) - 1 := by linarith
  have hd : 1 / ((k : ℝ) - 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd0 : 0 < 1 / ((k : ℝ) - 1) := by positivity
  have e : ∀ b : ℝ, b / ((k : ℝ) - 1) = b * (1 / (k - 1)) := fun b => by ring
  have a1 := leaf_ge (by norm_num) hC hT hij (a := 1 / 20) (b := 1 / 60) (x := 1 / 900) (lo := 2 / 45) (hi := 1 / 20)
    (by norm_num) (by norm_num) (by rw [e]; linarith) (by rw [e]; linarith) (by norm_num)
  have a2 := leaf_ge (by norm_num) hC hT hij (a := 1 / 20) (b := 1 / 60) (x := 1 / 180) (lo := 2 / 45) (hi := 1 / 20)
    (by norm_num) (by norm_num) (by rw [e]; linarith) (by rw [e]; linarith) (by norm_num)
  have a3 := leaf_ge (by norm_num) hC hT hij.symm (a := 3 / 20) (b := 1 / 20) (x := 1 / 180) (lo := 2 / 15)
    (hi := 3 / 20) (by norm_num) (by norm_num) (by rw [e]; linarith) (by rw [e]; linarith) (by norm_num)
  -- the tree
  have hN : ∀ r : ℝ, expRange k (r • lead j) = |r| := fun r => by
    rw [gain_experts.N_smul, expRange_lead hij.symm, mul_one]
  have key := homValue_mean gain_experts hC hT
    (.node ((1 / 30 : ℝ) • lead j) (.node ((1 / 15 : ℝ) • lead j) .leaf .leaf) .leaf)
    ((1 / 20 : ℝ) • (lead i + lead j)) zero_le_one
  simp only [FairTree.mean_node, FairTree.mean_leaf, hN, sq_abs] at key
  rw [show (1 / 20 : ℝ) • (lead i + lead j) + (1 / 30 : ℝ) • lead j + (1 / 15 : ℝ) • lead j
      = (3 / 20 : ℝ) • lead j + (1 / 20 : ℝ) • lead i by module,
    show (1 / 20 : ℝ) • (lead i + lead j) + (1 / 30 : ℝ) • lead j - (1 / 15 : ℝ) • lead j
      = (1 / 20 : ℝ) • lead i + (1 / 60 : ℝ) • lead j by module,
    show (1 / 20 : ℝ) • (lead i + lead j) - (1 / 30 : ℝ) • lead j
      = (1 / 20 : ℝ) • lead i + (1 / 60 : ℝ) • lead j by module,
    show (1 : ℝ) + (1 / 30) ^ 2 + (1 / 15) ^ 2 = 1 + 1 / 180 by norm_num,
    show (1 : ℝ) + (1 / 30) ^ 2 = 1 + 1 / 900 by norm_num] at key
  -- `m(1/20)`
  have hm : m (1 / 20) ≤ -1 + 1 / 799 := by
    refine (m_le (by norm_num)).trans ?_
    have h1 := add_one_le_exp (-((1 / 20 : ℝ) ^ 2 / 2))
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at h1
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by norm_num))).trans (by norm_num)
  set C := gamma * (2 * ((k : ℝ) - 1) / k) + 1 / 25000 with hCdef
  obtain ⟨q, hqdef⟩ : ∃ q, -homValue (expGain k) (expRange k) C 0 1 = q := ⟨_, rfl⟩
  rw [hqdef] at a1 a2 a3 hq
  have hq1 : 437 / 5000 ≤ q := by
    have h1 : gamma < 13417 / 10000 := by nlinarith [gamma_sq_lt]
    nlinarith
  have hm' := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ q)
  have hfin := chord_nonpos gain_experts hC hT hmin (expRange_pair hij hli hlj) (r := 1 / 20) (δ := 1 / 10 ^ 8)
    (by norm_num) (by norm_num) (by
      rw [hqdef]
      norm_num at a1 a2 a3 key hm' ⊢
      linarith)
  norm_num at hfin

end HorizonPrices
