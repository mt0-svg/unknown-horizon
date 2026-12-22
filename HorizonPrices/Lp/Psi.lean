/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Lp.Omega
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The potential of the upper bound for `ℓ_p`

`φ(y) = -√(D - y²)` for `y ≤ y₀ = √(D - 1)`, and `φ = ψ` beyond. With `κ = y φ' - φ`:
`φ'' ≤ κ`, `D φ'(y) ≤ y κ(y)`, `κ` is positive and does not decrease on `[0, ∞)`, and `φ(y) ≥ φ'(ω) (y - ω)`.
-/

open Real Set Filter Topology UnknownHorizon

namespace HorizonPrices

variable {D : ℝ}

/-- The potential, for the clock `1`. -/
noncomputable def phi (D y : ℝ) : ℝ := if y ≤ √(D - 1) then -√(D - y ^ 2) else psi D y

/-- Its derivative. -/
noncomputable def dphi (D y : ℝ) : ℝ := if y ≤ √(D - 1) then y / √(D - y ^ 2) else dpsi D y

/-- Its second derivative. -/
noncomputable def ddphi (D y : ℝ) : ℝ :=
  if y ≤ √(D - 1) then D / √(D - y ^ 2) ^ 3 else psiA D * exp (y ^ 2 / 2)

/-- `κ = y φ' - φ`. -/
noncomputable def kap (D y : ℝ) : ℝ := y * dphi D y - phi D y

theorem one_le_sub_sq (hD : 1 ≤ D) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √(D - 1)) : 1 ≤ D - y ^ 2 := by
  have h1 := pow_le_pow_left₀ hy0 hy 2
  rw [y₀_sq hD] at h1
  linarith

/-- Two functions with the same value and the same derivative at `c`, glued. -/
theorem hasDerivAt_glue {f g : ℝ → ℝ} {c f' : ℝ} (h : f c = g c) (hf : HasDerivAt f f' c) (hg : HasDerivAt g f' c) :
    HasDerivAt (fun y => if y ≤ c then f y else g y) f' c := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]
  refine HasDerivWithinAt.union ?_ ?_
  · refine hf.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · rw [ite_eq_left (mem_Iic.1 hy)]
    · rw [ite_eq_left le_rfl]
  · refine hg.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · rcases (mem_Ici.1 hy).eq_or_lt with rfl | h1
      · rw [ite_eq_left le_rfl, h]
      · rw [ite_eq_right (not_le.2 h1)]
    · rw [ite_eq_left le_rfl, h]

/-- The glued function away from the point. -/
theorem hasDerivAt_ite {f g f' g' : ℝ → ℝ} {c y : ℝ} (hf : y ≤ c → HasDerivAt f (f' y) y)
    (hg : c ≤ y → HasDerivAt g (g' y) y) (h : f c = g c) (h' : f' c = g' c) :
    HasDerivAt (fun y => if y ≤ c then f y else g y) (if y ≤ c then f' y else g' y) y := by
  rcases lt_trichotomy y c with h1 | rfl | h1
  · rw [ite_eq_left h1.le]
    refine (hf h1.le).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h1] with z hz
    rw [ite_eq_left (le_of_lt hz)]
  · rw [ite_eq_left le_rfl]
    refine hasDerivAt_glue h (hf le_rfl) ?_
    rw [h']
    exact hg le_rfl
  · rw [ite_eq_right (not_le.2 h1)]
    refine (hg h1.le).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h1] with z hz
    rw [ite_eq_right (not_le.2 hz)]

/-- Near `[0, y₀]` the number `D - y²` is positive. -/
theorem sub_sq_pos (hD : 1 ≤ D) {y : ℝ} (hy0 : -1 / 2 ≤ y) (hy : y ≤ √(D - 1)) : 0 < D - y ^ 2 := by
  rcases le_total 0 y with h | h
  · linarith [one_le_sub_sq hD h hy]
  · have : y ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← neg_sq]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

theorem hasDerivAt_left {y : ℝ} (h : 0 < D - y ^ 2) : HasDerivAt (fun y => -√(D - y ^ 2)) (y / √(D - y ^ 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => D - y ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub D
  refine (h1.sqrt h.ne').fun_neg.congr_deriv ?_
  have := (sqrt_pos.2 h).ne'
  field_simp

theorem hasDerivAt_left' {y : ℝ} (h : 0 < D - y ^ 2) :
    HasDerivAt (fun y => y / √(D - y ^ 2)) (D / √(D - y ^ 2) ^ 3) y := by
  have h1 : HasDerivAt (fun y : ℝ => D - y ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub D
  have h2 := (sqrt_pos.2 h).ne'
  have h3 : √(D - y ^ 2) ^ 2 = D - y ^ 2 := sq_sqrt h.le
  refine ((hasDerivAt_id y).fun_div (h1.sqrt h.ne') h2).congr_deriv ?_
  simp only [id]
  rw [div_eq_div_iff (pow_ne_zero 2 h2) (pow_ne_zero 3 h2)]
  field_simp
  linear_combination h3

theorem sqrt_at_y₀ (hD : 1 ≤ D) : √(D - √(D - 1) ^ 2) = 1 := by
  rw [y₀_sq hD, sub_sub_cancel, sqrt_one]

theorem hasDerivAt_phi (hD : 1 ≤ D) {y : ℝ} (hy : -1 / 2 ≤ y) : HasDerivAt (phi D) (dphi D y) y := by
  refine hasDerivAt_ite (f' := fun y => y / √(D - y ^ 2)) (fun h => hasDerivAt_left (sub_sq_pos hD hy h))
    (fun _ => hasDerivAt_psi D y) ?_ ?_
  · rw [sqrt_at_y₀ hD, psi_y₀ hD]
  · rw [sqrt_at_y₀ hD, dpsi_y₀, div_one]

theorem hasDerivAt_dphi (hD : 1 ≤ D) {y : ℝ} (hy : -1 / 2 ≤ y) : HasDerivAt (dphi D) (ddphi D y) y := by
  refine hasDerivAt_ite (f' := fun y => D / √(D - y ^ 2) ^ 3) (g' := fun y => psiA D * exp (y ^ 2 / 2))
    (fun h => hasDerivAt_left' (sub_sq_pos hD hy h)) (fun _ => hasDerivAt_dpsi D y) ?_ ?_
  · rw [sqrt_at_y₀ hD, dpsi_y₀, div_one]
  · rw [sqrt_at_y₀ hD, psiA_mul_exp, one_pow, div_one]

/-! ## `κ` -/

theorem kap_left (hD : 1 ≤ D) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √(D - 1)) : kap D y = D / √(D - y ^ 2) := by
  have h := one_le_sub_sq hD hy0 hy
  have h1 := (sqrt_pos.2 (by linarith : 0 < D - y ^ 2)).ne'
  have h2 : √(D - y ^ 2) ^ 2 = D - y ^ 2 := sq_sqrt (by linarith)
  rw [kap, dphi, phi, ite_eq_left hy, ite_eq_left hy, sub_neg_eq_add, eq_div_iff h1]
  field_simp
  linarith

theorem kap_right {y : ℝ} (hy : √(D - 1) < y) : kap D y = psiA D * exp (y ^ 2 / 2) := by
  rw [kap, dphi, phi, ite_eq_right (not_le.2 hy), ite_eq_right (not_le.2 hy), dpsi, psi, m]
  ring

theorem hasDerivAt_kap (hD : 1 ≤ D) {y : ℝ} (hy : -1 / 2 ≤ y) : HasDerivAt (kap D) (y * ddphi D y) y := by
  refine (((hasDerivAt_id y).fun_mul (hasDerivAt_dphi hD hy)).fun_sub (hasDerivAt_phi hD hy)).congr_deriv ?_
  simp only [id]
  ring

theorem ddphi_nonneg (hD : 1 ≤ D) (y : ℝ) : 0 ≤ ddphi D y := by
  have := psiA_pos hD
  unfold ddphi
  split_ifs <;> positivity

theorem kap_mono (hD : 1 ≤ D) : MonotoneOn (kap D) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ fun y hy => ?_
  · exact fun y hy => (hasDerivAt_kap hD (by linarith [mem_Ici.1 hy])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_kap hD (by linarith [mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hy
    rw [(hasDerivAt_kap hD (by linarith [mem_Ioi.1 hy])).deriv]
    exact mul_nonneg (le_of_lt hy) (ddphi_nonneg hD y)

theorem phi_zero : phi D 0 = -√D := by
  rw [phi, ite_eq_left (sqrt_nonneg _), zero_pow two_ne_zero, sub_zero]

theorem dphi_zero : dphi D 0 = 0 := by
  rw [dphi, ite_eq_left (sqrt_nonneg _), zero_div]

theorem kap_pos (hD : 1 ≤ D) {y : ℝ} (hy : 0 ≤ y) : 0 < kap D y := by
  have h1 := kap_mono hD (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  have h2 : kap D 0 = √D := by rw [kap, phi_zero, zero_mul, zero_sub, neg_neg]
  rw [h2] at h1
  exact (sqrt_pos.2 (by linarith)).trans_le h1

/-- `φ'' ≤ κ`. -/
theorem ddphi_le_kap (hD : 1 ≤ D) {y : ℝ} (hy : 0 ≤ y) : ddphi D y ≤ kap D y := by
  rcases le_or_gt y √(D - 1) with h | h
  · rw [ddphi, ite_eq_left h, kap_left hD hy h]
    have h1 := one_le_sub_sq hD hy h
    have h2 : 1 ≤ √(D - y ^ 2) := one_le_sqrt.2 h1
    refine div_le_div_of_nonneg_left (by linarith) (by linarith) ?_
    calc √(D - y ^ 2) = √(D - y ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ √(D - y ^ 2) ^ 3 := pow_le_pow_right₀ h2 (by norm_num)
  · rw [ddphi, ite_eq_right (not_le.2 h), kap_right h]

/-- `D φ' ≤ y κ`. -/
theorem dphi_le_kap (hD : 1 ≤ D) {y : ℝ} (hy : 0 ≤ y) : D * dphi D y ≤ y * kap D y := by
  rcases le_or_gt y √(D - 1) with h | h
  · rw [dphi, ite_eq_left h, kap_left hD hy h]
    exact le_of_eq (by ring)
  · rw [dphi, ite_eq_right (not_le.2 h), kap_right h]
    have h1 : ∀ y, HasDerivAt (fun y => y * (psiA D * exp (y ^ 2 / 2)) - D * dpsi D y)
        (psiA D * exp (y ^ 2 / 2) * (y ^ 2 - (D - 1))) y := fun y => by
      refine (((hasDerivAt_id y).fun_mul ((hasDerivAt_exp_sq y).const_mul (psiA D))).fun_sub
        ((hasDerivAt_dpsi D y).const_mul D)).congr_deriv ?_
      simp only [id]
      ring
    have h2 : MonotoneOn (fun y => y * (psiA D * exp (y ^ 2 / 2)) - D * dpsi D y) (Ici √(D - 1)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici _)
        (continuous_iff_continuousAt.2 fun y => (h1 y).continuousAt).continuousOn
        (fun y _ => (h1 y).differentiableAt.differentiableWithinAt) fun y hy => by
          rw [interior_Ici] at hy
          rw [(h1 y).deriv]
          have h3 : D - 1 ≤ y ^ 2 := by
            rw [← y₀_sq hD]
            exact pow_le_pow_left₀ (sqrt_nonneg _) (le_of_lt hy) 2
          exact mul_nonneg (mul_pos (psiA_pos hD) (exp_pos _)).le (by linarith)
    have h3 := h2 (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h.le
    simp only at h3
    rw [psiA_mul_exp, dpsi_y₀] at h3
    linarith

theorem dphi_mono (hD : 1 ≤ D) : MonotoneOn (dphi D) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ fun y hy => ?_
  · exact fun y hy => (hasDerivAt_dphi hD (by linarith [mem_Ici.1 hy])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_dphi hD (by linarith [mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hy
    rw [(hasDerivAt_dphi hD (by linarith [mem_Ioi.1 hy])).deriv]
    exact ddphi_nonneg hD y

theorem dphi_nonneg (hD : 1 ≤ D) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ dphi D y := by
  have h := dphi_mono hD (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  rwa [dphi_zero] at h

theorem phi_mono (hD : 1 ≤ D) : MonotoneOn (phi D) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ fun y hy => ?_
  · exact fun y hy => (hasDerivAt_phi hD (by linarith [mem_Ici.1 hy])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_phi hD (by linarith [mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hy
    rw [(hasDerivAt_phi hD (by linarith [mem_Ioi.1 hy])).deriv]
    exact dphi_nonneg hD (le_of_lt hy)

theorem neg_sqrt_le_phi (hD : 1 ≤ D) {y : ℝ} (hy : 0 ≤ y) : -√D ≤ phi D y := by
  rw [← phi_zero]
  exact phi_mono hD (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy

/-- The tangent at `ω`, where `φ` vanishes. -/
theorem tangent_le_phi (hD : 1 ≤ D) {y : ℝ} (hy : 0 ≤ y) : dphi D (omega D) * (y - omega D) ≤ phi D y := by
  obtain ⟨h1, h2⟩ := omega_mem hD
  have hω := omega_pos hD
  have h3 : phi D (omega D) = 0 := by rw [phi, ite_eq_right (not_le.2 h1), h2]
  have hconv : ConvexOn ℝ (Ici 0) (phi D) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
      (fun y hy => (hasDerivAt_phi hD (by linarith [mem_Ici.1 hy])).continuousAt.continuousWithinAt)
      (fun y hy => ?_) fun x hx y hy hxy => ?_
    · rw [interior_Ici] at hy
      exact (hasDerivAt_phi hD (by linarith [mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx hy
      rw [(hasDerivAt_phi hD (by linarith [mem_Ioi.1 hx])).deriv, (hasDerivAt_phi hD (by linarith [mem_Ioi.1 hy])).deriv]
      exact dphi_mono hD (mem_Ici.2 (le_of_lt hx)) (mem_Ici.2 (le_of_lt hy)) hxy
  have hd := hasDerivAt_phi hD (by linarith : -1 / 2 ≤ omega D)
  rcases lt_trichotomy y (omega D) with h | rfl | h
  · have h4 := hconv.slope_le_of_hasDerivAt (mem_Ici.2 hy) (mem_Ici.2 hω.le) h hd
    rw [slope_def_field, h3, zero_sub, div_le_iff₀ (by linarith)] at h4
    linarith
  · rw [sub_self, mul_zero, h3]
  · have h4 := hconv.le_slope_of_hasDerivAt (mem_Ici.2 hω.le) (mem_Ici.2 hy) h hd
    rwa [slope_def_field, h3, sub_zero, le_div_iff₀ (by linarith)] at h4

theorem dphi_omega_pos (hD : 1 ≤ D) : 0 < dphi D (omega D) := by
  have h := (omega_mem hD).1
  rw [dphi, ite_eq_right (not_le.2 h)]
  exact dpsi_pos hD h

end HorizonPrices
