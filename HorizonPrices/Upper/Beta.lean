/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Free
public import HorizonPrices.Upper.Leader
public import UnknownHorizon.Prices

@[expose] public section

/-!
# The bound `β_k / 2` is not the price for `k ≥ 3`

`θ(y) = (1/η) ∑ (m(y_i) - a y_i)` is the potential of `experts_upper_beta`. With `W(y) = exp(y²/2)`, `B_A = ∑ ±W(y_i)` (`+` on `A`)
and `M = ∑ W(y_i)`, the best direction for the cost `1_A` leaves the room `B_A² / (η M)`. The bound from below is reached at `k`
points only, where no `B_A` is `0` (`leader_lt`). Let `φ = (∏_A B_A)⁴`: where some `B_A` is `0` it vanishes with its two first
derivatives, so `θ + s (μ φ - 1)` has room everywhere for small `s`, and it is above `θ` at the `k` points if `μ` is large.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter UnknownHorizon Metric
open scoped Topology

namespace HorizonPrices

/-! ## A small perturbation on a compact set -/

theorem eventually_pos {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {E h : X → ℝ} (hE : Continuous E)
    (hh : Continuous h) (h0 : ∀ x ∈ K, 0 ≤ E x) (h1 : ∀ x ∈ K, E x = 0 → 0 < h x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ K, 0 < E x + s * h x := by
  rcases (K ∩ {x | h x ≤ 0}).eq_empty_or_nonempty with he | hne
  · filter_upwards [self_mem_nhdsWithin] with s hs x hx
    have hx' : 0 < h x := by
      by_contra h2
      have : x ∈ K ∩ {x | h x ≤ 0} := ⟨hx, not_lt.1 h2⟩
      rw [he] at this
      exact this
    exact add_pos_of_nonneg_of_pos (h0 x hx) (mul_pos hs hx')
  · obtain ⟨x₀, hx₀, hmin⟩ := (hK.inter_right (isClosed_le hh continuous_const)).exists_isMinOn hne hE.continuousOn
    have he : 0 < E x₀ := lt_of_le_of_ne (h0 x₀ hx₀.1) fun h2 => absurd (h1 x₀ hx₀.1 h2.symm) (not_lt.2 hx₀.2)
    obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
    have hH0 : 0 < max H 0 + 1 := by linarith [le_max_right H 0]
    filter_upwards [Ioc_mem_nhdsGT (div_pos he hH0)] with s hs x hx
    rcases lt_or_ge 0 (h x) with h2 | h2
    · exact add_pos_of_nonneg_of_pos (h0 x hx) (mul_pos hs.1 h2)
    · have h3 : E x₀ ≤ E x := hmin (⟨hx, h2⟩ : x ∈ K ∩ {x | h x ≤ 0})
      have h4 : -(max H 0) ≤ h x := (abs_le.1 ((hH x hx).trans (le_max_left H 0))).1
      have h5 := (le_div_iff₀ hH0).1 hs.2
      have h6 := mul_le_mul_of_nonneg_left h4 hs.1.le
      linarith [hs.1]

variable {k : ℕ}

/-! ## Sums of functions of one coordinate -/

section Sep

variable {g g' g'' : ℝ → ℝ} (h : ∀ s, HasDerivAt g (g' s) s) (h' : ∀ s, HasDerivAt g' (g'' s) s)
include h

theorem hasFDerivAt_sep (y : Fin k → ℝ) :
    HasFDerivAt (fun y : Fin k → ℝ => ∑ i, g (y i)) (∑ i, g' (y i) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) y :=
  HasFDerivAt.fun_sum fun i _ => (h (y i)).comp_hasFDerivAt y (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt

theorem fderiv_sep (y v : Fin k → ℝ) : fderiv ℝ (fun y : Fin k → ℝ => ∑ i, g (y i)) y v = ∑ i, g' (y i) * v i := by
  rw [(hasFDerivAt_sep h y).fderiv, _root_.sum_apply]
  rfl

include h'

theorem fderiv_fderiv_sep (y u v : Fin k → ℝ) :
    fderiv ℝ (fderiv ℝ fun y : Fin k → ℝ => ∑ i, g (y i)) y u v = ∑ i, g'' (y i) * u i * v i := by
  have e : fderiv ℝ (fun y : Fin k → ℝ => ∑ i, g (y i))
      = fun y => ∑ i, g' (y i) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ) :=
    funext fun y => (hasFDerivAt_sep h y).fderiv
  have h2 : HasFDerivAt (fun y : Fin k → ℝ => ∑ i, g' (y i) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ))
      (∑ i, (g'' (y i) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)).smulRight
        (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) y :=
    HasFDerivAt.fun_sum fun i _ => by
      have h3 : HasFDerivAt (fun y : Fin k → ℝ => g' (y i))
          (g'' (y i) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) y :=
        (h' (y i)).comp_hasFDerivAt y (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt
      exact h3.smul_const (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)
  rw [e, h2.fderiv, _root_.sum_apply, _root_.sum_apply]
  rfl

theorem contDiff_sep (hc : Continuous g'') : ContDiff ℝ 2 fun y : Fin k → ℝ => ∑ i, g (y i) := by
  have h2 : ContDiff ℝ 1 g' := contDiff_one_iff_deriv.2 ⟨fun s => (h' s).differentiableAt, by
    rw [funext fun s => (h' s).deriv]
    exact hc⟩
  have h3 : ContDiff ℝ (1 + 1) g := contDiff_succ_iff_deriv.2 ⟨fun s => (h s).differentiableAt, fun h4 => by simp at h4, by
    rw [funext fun s => (h s).deriv]
    exact h2⟩
  rw [one_add_one_eq_two] at h3
  exact ContDiff.sum fun i _ => h3.comp (contDiff_apply ℝ ℝ i)

end Sep

/-! ## The potential of `β_k` -/

/-- `(m(s) - a s) / η`. -/
noncomputable def cell (k : ℕ) (s : ℝ) : ℝ := (m s - tilt k * s) / slopeSum k

theorem hasDerivAt_cell (s : ℝ) : HasDerivAt (cell k) ((expInt s - tilt k) / slopeSum k) s :=
  (((hasDerivAt_m s).fun_sub ((hasDerivAt_id s).const_mul (tilt k))).div_const (slopeSum k)).congr_deriv (by rw [mul_one])

theorem hasDerivAt_cell' (s : ℝ) :
    HasDerivAt (fun s => (expInt s - tilt k) / slopeSum k) (exp (s ^ 2 / 2) / slopeSum k) s :=
  ((hasDerivAt_expInt s).sub_const (tilt k)).div_const (slopeSum k)

/-- `θ(y) = (1/η) ∑ (m(y_i) - a y_i)`. -/
noncomputable def pots (k : ℕ) (y : Fin k → ℝ) : ℝ := ∑ i, cell k (y i)

theorem contDiff_pots : ContDiff ℝ 2 (pots k) :=
  contDiff_sep hasDerivAt_cell hasDerivAt_cell' (continuous_exp_sq.div_const _)

theorem fderiv_pots (y v : Fin k → ℝ) : fderiv ℝ (pots k) y v = ∑ i, (expInt (y i) - tilt k) / slopeSum k * v i :=
  fderiv_sep hasDerivAt_cell y v

theorem fderiv_fderiv_pots (y u v : Fin k → ℝ) :
    fderiv ℝ (fderiv ℝ (pots k)) y u v = ∑ i, exp (y i ^ 2 / 2) / slopeSum k * u i * v i :=
  fderiv_fderiv_sep hasDerivAt_cell hasDerivAt_cell' y u v

/-- `M = ∑ W(y_i)`. -/
noncomputable def mass (y : Fin k → ℝ) : ℝ := ∑ i, exp (y i ^ 2 / 2)

/-- `B_A = ∑ ±W(y_i)`, with `+` on `A`. -/
noncomputable def bal (A : Finset (Fin k)) (y : Fin k → ℝ) : ℝ := ∑ i, exp (y i ^ 2 / 2) * (2 * one A i - 1)

theorem contDiff_bal (A : Finset (Fin k)) : ContDiff ℝ 2 (bal A) :=
  ContDiff.sum fun i _ => ((((contDiff_apply ℝ ℝ i).pow 2).div_const 2).exp).mul contDiff_const

theorem mass_pos [NeZero k] (y : Fin k → ℝ) : 0 < mass y := sum_pos (fun _ _ => exp_pos _) ⟨0, mem_univ 0⟩

theorem continuous_mass : Continuous (mass (k := k)) :=
  continuous_finsetSum _ fun i _ => continuous_exp_sq.comp (continuous_apply i)

/-- The constant of the direction, `-1 - B_A / M`. -/
noncomputable def shift (A : Finset (Fin k)) (y : Fin k → ℝ) : ℝ := -1 - bal A y / mass y

theorem continuous_shift [NeZero k] (A : Finset (Fin k)) : Continuous (shift A) :=
  continuous_const.sub ((contDiff_bal A).continuous.div continuous_mass fun y => (mass_pos y).ne')

theorem euler_pots (y : Fin k → ℝ) : euler (pots k) y = mass y / slopeSum k := by
  rw [euler, fderiv_pots, pots, mass, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [cell, m]
  ring

/-- The room of the potential. -/
theorem room_pots [NeZero k] (A : Finset (Fin k)) (y : Fin k → ℝ) :
    euler (pots k) y - fderiv ℝ (fderiv ℝ (pots k)) y (dir shift A y) (dir shift A y)
      = bal A y ^ 2 / (mass y * slopeSum k) := by
  have hM := (mass_pos y).ne'
  set b := bal A y / mass y with hb
  have hbM : b * mass y = bal A y := div_mul_cancel₀ _ hM
  have e : ∀ i, exp (y i ^ 2 / 2) / slopeSum k * dir shift A y i * dir shift A y i
      = (1 + b ^ 2) / slopeSum k * exp (y i ^ 2 / 2)
        - 2 * b / slopeSum k * (exp (y i ^ 2 / 2) * (2 * one A i - 1)) := fun i => by
    have h1 : one A i * one A i = one A i := by
      rw [one]
      split_ifs <;> norm_num
    have h2 : dir shift A y i * dir shift A y i = 1 + b ^ 2 - 2 * b * (2 * one A i - 1) := by
      rw [dir, shift, ← hb]
      linear_combination 4 * h1
    rw [mul_assoc, h2]
    ring
  rw [euler_pots, fderiv_fderiv_pots, sum_congr rfl fun i _ => e i, sum_sub_distrib, ← mul_sum, ← mul_sum]
  change mass y / slopeSum k - ((1 + b ^ 2) / slopeSum k * mass y - 2 * b / slopeSum k * bal A y) = _
  have e2 : bal A y ^ 2 / (mass y * slopeSum k) = b * bal A y / slopeSum k := by
    rw [hb, div_mul_eq_mul_div, div_div, sq]
  rw [e2, ← hbM]
  ring

/-! ## The function that vanishes with the balances -/

/-- `φ = (∏_A B_A)⁴`. -/
noncomputable def flat (y : Fin k → ℝ) : ℝ := (∏ A, bal A y) ^ 4

theorem contDiff_prod_bal : ContDiff ℝ 2 fun y : Fin k → ℝ => ∏ A, bal A y := contDiff_prod fun A _ => contDiff_bal A

theorem contDiff_flat : ContDiff ℝ 2 (flat (k := k)) := contDiff_prod_bal.pow 4

theorem hasFDerivAt_flat (y : Fin k → ℝ) : HasFDerivAt (flat (k := k))
    ((4 * (∏ A, bal A y) ^ 3) • fderiv ℝ (fun y : Fin k → ℝ => ∏ A, bal A y) y) y := by
  have h := (hasDerivAt_pow 4 (∏ A, bal A y)).comp_hasFDerivAt y
    ((contDiff_prod_bal.differentiable (by norm_num)) y).hasFDerivAt
  norm_num at h
  exact h

/-- Where one balance is `0`, `φ` vanishes with its first two derivatives. -/
theorem flat_zero {A : Finset (Fin k)} {y : Fin k → ℝ} (h : bal A y = 0) :
    flat y = 0 ∧ fderiv ℝ flat y = 0 ∧ fderiv ℝ (fderiv ℝ flat) y = 0 := by
  have h0 : ∏ A, bal A y = 0 := prod_eq_zero (mem_univ A) h
  have e : fderiv ℝ (flat (k := k))
      = fun y => (4 * (∏ A, bal A y) ^ 3) • fderiv ℝ (fun y : Fin k → ℝ => ∏ A, bal A y) y :=
    funext fun y => (hasFDerivAt_flat y).fderiv
  refine ⟨by rw [flat, h0]; norm_num, by rw [e]; simp [h0], ?_⟩
  have h1 := ((hasDerivAt_pow 3 (∏ A, bal A y)).const_mul 4).comp_hasFDerivAt y
    ((contDiff_prod_bal.differentiable (by norm_num)) y).hasFDerivAt
  have h2 := ((contDiff_prod_bal (k := k).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
  have h3 := h1.fun_smul h2
  rw [e]
  refine h3.fderiv.trans ?_
  simp [h0]

/-! ## The contact points -/

/-- `m` is strictly above its tangent lines. -/
theorem tangent_lt {x y : ℝ} (h : x ≠ y) : m x + expInt x * (y - x) < m y := by
  have h1 := tangent_le hasDerivAt_m strictMono_expInt.monotone x ((x + y) / 2)
  have h2 := tangent_le hasDerivAt_m strictMono_expInt.monotone ((x + y) / 2) y
  have h3 : 0 < (expInt ((x + y) / 2) - expInt x) * (y - x) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact mul_pos (sub_pos.2 (strictMono_expInt (by linarith))) (by linarith)
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (strictMono_expInt (by linarith))) (by linarith)
  linarith

/-- The follower's coordinate at the contact, `β / (k - 1)`. -/
noncomputable def follow (k : ℕ) : ℝ := expertBeta k / (k - 1)

/-- The contact points: the leader `i` at `-β`, the others at `β / (k - 1)`. -/
noncomputable def contact (i : Fin k) : Fin k → ℝ := fun j => if j = i then -expertBeta k else follow k

/-- The bound from below, and where it is reached. -/
theorem pots_contact (hk : 2 ≤ k) (y : Fin k → ℝ) (i : Fin k) :
    0 ≤ pots k y + y i + expertBeta k ∧ (pots k y + y i + expertBeta k = 0 → y = contact i) := by
  have hn := one_le_sub_one hk
  have hη := slopeSum_pos hk
  have hβ := (expertBetaEq_iff _).1 (expertBeta_mem hk).2
  set β := expertBeta k with hβdef
  have ht : ((k : ℝ) - 1) * follow k = β := mul_div_cancel₀ _ (by linarith)
  have hm : m β + (k - 1) * m (follow k) = 0 := hβ
  have ha : expInt (follow k) = tilt k := rfl
  -- the two kinds of terms
  set d₁ := m (y i) - (m (-β) + expInt (-β) * (y i - -β)) with hd₁
  set d₂ : Fin k → ℝ := fun j => m (y j) - (m (follow k) + expInt (follow k) * (y j - follow k)) with hd₂
  have p1 : 0 ≤ d₁ := sub_nonneg.2 (tangent_le hasDerivAt_m strictMono_expInt.monotone _ _)
  have p2 : ∀ j, 0 ≤ d₂ j := fun j => sub_nonneg.2 (tangent_le hasDerivAt_m strictMono_expInt.monotone _ _)
  have p3 : 0 ≤ ∑ j ∈ univ.erase i, d₂ j := sum_nonneg fun j _ => p2 j
  have hcard : ((univ.erase i).card : ℝ) = k - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have key : slopeSum k * (pots k y + y i + β) = d₁ + ∑ j ∈ univ.erase i, d₂ j := by
    have e1 : slopeSum k * pots k y = ∑ j, (m (y j) - tilt k * y j) := by
      rw [pots, mul_sum]
      exact sum_congr rfl fun j _ => mul_div_cancel₀ _ hη.ne'
    have e2 : ∑ j ∈ univ.erase i, d₂ j
        = ∑ j ∈ univ.erase i, (m (y j) - tilt k * y j) - (k - 1) * (m (follow k) - tilt k * follow k) := by
      rw [← hcard, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [hd₂, ha]; ring
    have e3 : slopeSum k = expInt β + tilt k := rfl
    rw [mul_add, mul_add, e1, e2, ← add_sum_erase _ _ (mem_univ i), hd₁, m_neg, expInt_neg, e3]
    linear_combination hm - tilt k * ht
  refine ⟨?_, fun h0 => ?_⟩
  · refine le_of_mul_le_mul_left ?_ hη
    rw [mul_zero, key]
    exact add_nonneg p1 p3
  · rw [h0, mul_zero] at key
    have q1 : d₁ = 0 := by linarith
    have q2 : ∀ j ∈ univ.erase i, d₂ j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => p2 j).1 (by linarith)
    funext j
    rw [contact]
    split_ifs with hj
    · by_contra h2
      rw [hj] at h2
      have := tangent_lt (Ne.symm h2)
      linarith
    · by_contra h2
      have h3 : d₂ j = 0 := q2 j (mem_erase.2 ⟨hj, mem_univ j⟩)
      have h4 := tangent_lt (Ne.symm h2)
      simp only [hd₂] at h3
      linarith

/-- No balance is `0` at a contact point. -/
theorem flat_contact_pos (hk : 3 ≤ k) (i : Fin k) : 0 < flat (contact i) := by
  have hk2 : 2 ≤ k := by omega
  have hn : (1 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hβ := (expertBetaEq_iff _).1 (expertBeta_mem hk2).2
  have ht : ((k : ℝ) - 1) * follow k = expertBeta k := mul_div_cancel₀ _ (by linarith)
  have ht0 : 0 < follow k := div_pos (expertBeta_mem hk2).1 (by linarith)
  have hW := leader_lt hn ht0 (by rw [ht]; exact hβ)
  rw [ht] at hW
  have hcard : ((univ.erase i).card : ℝ) = k - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hb : ∀ A : Finset (Fin k), bal A (contact i) ≠ 0 := fun A h0 => by
    have hs : ∀ j, |2 * one A j - 1| = 1 := fun j => by
      rw [one]
      split_ifs <;> norm_num
    rw [bal, ← add_sum_erase _ _ (mem_univ i)] at h0
    have e1 : exp (contact i i ^ 2 / 2) = exp (expertBeta k ^ 2 / 2) := by rw [contact, ite_eq_left rfl, neg_sq]
    have h1 : |∑ j ∈ univ.erase i, exp (contact i j ^ 2 / 2) * (2 * one A j - 1)| ≤ (k - 1) * exp (follow k ^ 2 / 2) := by
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      rw [← hcard, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun j hj => ?_
      rw [abs_mul, hs, mul_one, abs_of_pos (exp_pos _), contact, ite_eq_right (mem_erase.1 hj).1]
    have h2 : |exp (contact i i ^ 2 / 2) * (2 * one A i - 1)| = exp (expertBeta k ^ 2 / 2) := by
      rw [abs_mul, hs, mul_one, abs_of_pos (exp_pos _), e1]
    rw [eq_neg_of_add_eq_zero_left h0, abs_neg] at h2
    linarith
  have h3 : ∏ A, bal A (contact i) ≠ 0 := prod_ne_zero_iff.2 fun A _ => hb A
  rw [flat]
  positivity

/-! ## The perturbed potential -/

/-- `θ + s (μ φ - 1)`. -/
noncomputable def pert (k : ℕ) (μ s : ℝ) (y : Fin k → ℝ) : ℝ := pots k y + (s * μ) * flat y - s

theorem contDiff_pert (μ s : ℝ) : ContDiff ℝ 2 (pert k μ s) :=
  (contDiff_pots.add (contDiff_const.mul contDiff_flat)).sub contDiff_const

theorem fderiv_pert (μ s : ℝ) : fderiv ℝ (pert k μ s) = fun y => fderiv ℝ (pots k) y + (s * μ) • fderiv ℝ flat y :=
  funext fun y => ((((contDiff_pots.differentiable (by norm_num)) y).hasFDerivAt.fun_add
    (((contDiff_flat.differentiable (by norm_num)) y).hasFDerivAt.const_mul (s * μ))).sub_const s).fderiv

theorem fderiv_fderiv_pert (μ s : ℝ) (y : Fin k → ℝ) :
    fderiv ℝ (fderiv ℝ (pert k μ s)) y = fderiv ℝ (fderiv ℝ (pots k)) y + (s * μ) • fderiv ℝ (fderiv ℝ flat) y := by
  have d1 := ((contDiff_pots (k := k)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have d2 := ((contDiff_flat (k := k)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_pert]
  exact ((d1 y).hasFDerivAt.fun_add ((d2 y).hasFDerivAt.fun_const_smul (s * μ))).fderiv

/-- **The bound of `experts_upper_beta` is not the price**, for three experts or more. -/
theorem expertPrice_lt_beta {k : ℕ} (hk : 3 ≤ k) : expertPrice k < ((expertBeta k / 2 : ℝ) : EReal) := by
  have : NeZero k := ⟨by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hη := slopeSum_pos hk2
  have hβ := (expertBeta_mem hk2).1
  have hn := one_le_sub_one hk2
  set β := expertBeta k with hβdef
  set r := β + 1 with hr
  have hr0 : 0 < r := by linarith
  have hK : IsCompact (closedBall (0 : Fin k → ℝ) r) := isCompact_closedBall _ _
  -- `μ` large
  obtain ⟨μ₀, hμ₀⟩ := Finite.exists_le fun i : Fin k => 1 / flat (contact i)
  set μ := μ₀ + 1 with hμ
  have hμc : ∀ i : Fin k, 0 < μ * flat (contact i) - 1 := fun i => by
    have h1 := (div_lt_iff₀ (flat_contact_pos hk i)).1 (lt_of_le_of_lt (hμ₀ i) (lt_add_one μ₀))
    linarith
  -- continuity
  have cf := (contDiff_flat (k := k)).continuous
  have cf1 : Continuous (fderiv ℝ (flat (k := k))) := contDiff_flat.continuous_fderiv (by norm_num)
  have cf2 : Continuous (fderiv ℝ (fderiv ℝ (flat (k := k)))) :=
    (contDiff_flat.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have cp := (contDiff_pots (k := k)).continuous
  have cp1 : Continuous (fderiv ℝ (pots k)) := contDiff_pots.continuous_fderiv (by norm_num)
  have cd := fun A : Finset (Fin k) => continuous_dir continuous_shift A
  -- `s` small
  have s1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ A : Finset (Fin k), ∀ y ∈ closedBall (0 : Fin k → ℝ) r,
      0 < bal A y ^ 2 / (mass y * slopeSum k)
        + s * (1 + μ * (euler flat y - fderiv ℝ (fderiv ℝ flat) y (dir shift A y) (dir shift A y))) :=
    eventually_all.2 fun A => eventually_pos hK
      (((contDiff_bal A).continuous.pow 2).div (continuous_mass.mul continuous_const)
        fun y => (mul_pos (mass_pos y) hη).ne')
      (continuous_const.add (continuous_const.mul (((cf1.clm_apply continuous_id).sub cf).sub
        ((cf2.clm_apply (cd A)).clm_apply (cd A)))))
      (fun y _ => div_nonneg (sq_nonneg _) (mul_pos (mass_pos y) hη).le) fun y _ h0 => by
        have h1 : bal A y = 0 := by
          rcases div_eq_zero_iff.1 h0 with h2 | h2
          · exact pow_eq_zero_iff two_ne_zero |>.1 h2
          · exact absurd h2 (mul_pos (mass_pos y) hη).ne'
        obtain ⟨f0, f1, f2⟩ := flat_zero h1
        rw [euler, f0, f1, f2]
        simp
  have s2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i : Fin k, ∀ y ∈ closedBall (0 : Fin k → ℝ) r,
      0 < (pots k y + y i + β) + s * (μ * flat y - 1) :=
    eventually_all.2 fun i => eventually_pos hK ((cp.add (continuous_apply i)).add continuous_const)
      ((continuous_const.mul cf).sub continuous_const) (fun y _ => (pots_contact hk2 y i).1) fun y _ h0 => by
        rw [(pots_contact hk2 y i).2 h0]
        exact hμc i
  have s3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i : Fin k, ∀ y ∈ closedBall (0 : Fin k → ℝ) r ∩ {y | y i = r},
      0 < fderiv ℝ (pots k) y (Pi.single i 1) + s * (μ * fderiv ℝ flat y (Pi.single i 1)) :=
    eventually_all.2 fun i => by
      have h1 : ∀ y ∈ closedBall (0 : Fin k → ℝ) r ∩ {y | y i = r}, 0 < fderiv ℝ (pots k) y (Pi.single i 1) := fun y hy => by
        have h2 : y i = r := hy.2
        rw [fderiv_pots, sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          fun h => absurd (mem_univ i) h, Pi.single_eq_same, mul_one, h2]
        have h3 : β / ((k : ℝ) - 1) ≤ β := div_le_self hβ.le hn
        exact div_pos (sub_pos.2 (strictMono_expInt (by linarith : β / ((k : ℝ) - 1) < r))) hη
      exact eventually_pos (hK.inter_right (isClosed_eq (continuous_apply i) continuous_const))
        (cp1.clm_apply continuous_const) (continuous_const.mul (cf1.clm_apply continuous_const))
        (fun y hy => (h1 y hy).le) fun y hy h0 => absurd h0 (h1 y hy).ne'
  have s4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i : Fin k, ∀ y ∈ closedBall (0 : Fin k → ℝ) r ∩ {y | y i = -r},
      0 < (-1 - fderiv ℝ (pots k) y (Pi.single i 1)) + s * (-(μ * fderiv ℝ flat y (Pi.single i 1))) :=
    eventually_all.2 fun i => by
      have h1 : ∀ y ∈ closedBall (0 : Fin k → ℝ) r ∩ {y | y i = -r},
          0 < -1 - fderiv ℝ (pots k) y (Pi.single i 1) := fun y hy => by
        have h2 : y i = -r := hy.2
        rw [fderiv_pots, sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          fun h => absurd (mem_univ i) h, Pi.single_eq_same, mul_one, h2, expInt_neg]
        have h3 : expInt β < expInt r := strictMono_expInt (by linarith)
        have h4 : slopeSum k = expInt β + tilt k := rfl
        have h5 : (-expInt r - tilt k) / slopeSum k < -1 := by
          rw [div_lt_iff₀ hη]
          linarith
        linarith
      exact eventually_pos (hK.inter_right (isClosed_eq (continuous_apply i) continuous_const))
        (continuous_const.sub (cp1.clm_apply continuous_const)) (continuous_const.mul (cf1.clm_apply continuous_const)).neg
        (fun y hy => (h1 y hy).le) fun y hy h0 => absurd h0 (h1 y hy).ne'
  obtain ⟨s, ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩⟩ := (((s1.and s2).and s3).and s4).exists
  -- `ρ` small
  have s5 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i : Fin k, ∀ y ∈ closedBall (0 : Fin k → ℝ) r,
      0 < ((pots k y + y i + β) + s * (μ * flat y - 1)) + ρ * (-1) :=
    eventually_all.2 fun i => eventually_pos hK
      (((cp.add (continuous_apply i)).add continuous_const).add
        (continuous_const.mul ((continuous_const.mul cf).sub continuous_const))) continuous_const
      (fun y hy => (g2 i y hy).le) fun y hy h0 => absurd h0 (g2 i y hy).ne'
  obtain ⟨ρ, hρ, g5⟩ := (eventually_mem_nhdsWithin.and s5).exists
  have hρ0 : 0 < ρ := hρ
  refine lt_of_le_of_lt (expertPrice_le_of_free (P := β - ρ) hr0 (contDiff_pert (k := k) μ s) (c := shift) continuous_shift
    (fun y hy A => ?_) (fun y hy i => ?_) (fun y hy i hi => ?_) fun y hy i hi => ?_)
    (EReal.coe_lt_coe_iff.2 (by linarith))
  · have h1 := g1 A y hy
    rw [← room_pots A y] at h1
    have e : euler (pert k μ s) y = euler (pots k) y + s * μ * euler flat y + s := by
      rw [euler, euler, euler, fderiv_pert, pert]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    rw [e, fderiv_fderiv_pert]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linarith
  · have h1 := g5 i y hy
    rw [pert]
    linarith
  · have h1 := g3 i y ⟨hy, hi⟩
    rw [fderiv_pert]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linarith
  · have h1 := g4 i y ⟨hy, hi⟩
    rw [fderiv_pert]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linarith

theorem expertPrice_eq_beta_iff {k : ℕ} (hk : 2 ≤ k) : expertPrice k = ((expertBeta k / 2 : ℝ) : EReal) ↔ k = 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra h2
    exact (expertPrice_lt_beta (by omega : 3 ≤ k)).ne h
  · rintro rfl
    rw [expertPrice_two, expertBeta_two]

end HorizonPrices
