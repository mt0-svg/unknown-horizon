/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Defs
public import UnknownHorizon.Gamma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The constant `ω(D)`

With `y₀ = √(D - 1)`, `ψ` is the solution of `ψ'' = y ψ' - ψ` with `ψ(y₀) = -1`
and `ψ'(y₀) = y₀`; it is `a m(y) + b y`, and `ω(D)` is its zero beyond `y₀`.
-/

open Real Set Filter Topology UnknownHorizon

namespace HorizonPrices

variable {D : ℝ}

/-- The coefficient of `m`. -/
noncomputable def psiA (D : ℝ) : ℝ := D * exp (-(√(D - 1) ^ 2 / 2))

/-- The coefficient of `y`. -/
noncomputable def psiB (D : ℝ) : ℝ := √(D - 1) - psiA D * expInt √(D - 1)

noncomputable def psi (D y : ℝ) : ℝ := psiA D * m y + psiB D * y

/-- The derivative of `ψ`. -/
noncomputable def dpsi (D y : ℝ) : ℝ := psiA D * expInt y + psiB D

theorem hasDerivAt_psi (D y : ℝ) : HasDerivAt (psi D) (dpsi D y) y := by
  have h := ((hasDerivAt_m y).const_mul (psiA D)).fun_add ((hasDerivAt_id y).const_mul (psiB D))
  rw [mul_one] at h
  exact h

theorem hasDerivAt_dpsi (D y : ℝ) : HasDerivAt (dpsi D) (psiA D * exp (y ^ 2 / 2)) y :=
  ((hasDerivAt_expInt y).const_mul (psiA D)).add_const (psiB D)

theorem continuous_psi (D : ℝ) : Continuous (psi D) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_psi D y).continuousAt

theorem psiA_pos (hD : 1 ≤ D) : 0 < psiA D := mul_pos (by linarith) (exp_pos _)

theorem y₀_sq (hD : 1 ≤ D) : √(D - 1) ^ 2 = D - 1 := sq_sqrt (by linarith)

theorem psiA_mul_exp (D : ℝ) : psiA D * exp (√(D - 1) ^ 2 / 2) = D := by
  rw [psiA, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem dpsi_y₀ (D : ℝ) : dpsi D √(D - 1) = √(D - 1) := by
  rw [dpsi, psiB]
  ring

theorem psi_y₀ (hD : 1 ≤ D) : psi D √(D - 1) = -1 := by
  have h1 := psiA_mul_exp D
  have h2 := y₀_sq hD
  have e : psi D √(D - 1) = √(D - 1) ^ 2 - psiA D * exp (√(D - 1) ^ 2 / 2) := by
    rw [psi, psiB, m]
    ring
  rw [e, h1, h2]
  ring

theorem strictMono_dpsi (hD : 1 ≤ D) : StrictMono (dpsi D) := fun x y h => by
  have := mul_lt_mul_of_pos_left (strictMono_expInt h) (psiA_pos hD)
  simp only [dpsi]
  linarith

theorem dpsi_pos (hD : 1 ≤ D) {y : ℝ} (hy : √(D - 1) < y) : 0 < dpsi D y := by
  have h1 := strictMono_dpsi hD hy
  rw [dpsi_y₀] at h1
  exact (sqrt_nonneg _).trans_lt h1

theorem strictMonoOn_psi (hD : 1 ≤ D) : StrictMonoOn (psi D) (Ici √(D - 1)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_psi D).continuousOn fun y hy => by
    rw [interior_Ici] at hy
    rw [(hasDerivAt_psi D y).deriv]
    exact dpsi_pos hD hy

/-- The equation of the statement is `ψ(y) = 0`. -/
theorem omegaEq_iff (hD : 1 ≤ D) {y : ℝ} (hy : 0 < y) : OmegaEq D y ↔ psi D y = 0 := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => exp (u ^ 2 / 2)) MeasureTheory.volume a b := fun a b =>
    continuous_exp_sq.intervalIntegrable a b
  have h1 : ∫ u in √(D - 1)..y, exp (u ^ 2 / 2) = expInt y - expInt √(D - 1) :=
    (intervalIntegral.integral_interval_sub_left (hI 0 y) (hI 0 _)).symm
  have hA := psiA_pos hD
  have hD0 : 0 < D := by linarith
  have h2 : √(D - 1) * exp (√(D - 1) ^ 2 / 2) / D = √(D - 1) / psiA D := by
    rw [div_eq_div_iff hD0.ne' hA.ne']
    linear_combination √(D - 1) * psiA_mul_exp D
  have h3 : psi D y = psiA D * y * (expInt y - expInt √(D - 1) - (exp (y ^ 2 / 2) / y - √(D - 1) / psiA D)) := by
    rw [psi, psiB, m]
    field_simp
    ring
  rw [OmegaEq, h1, h2, h3, mul_eq_zero, or_iff_right (mul_pos hA hy).ne', sub_eq_zero]

theorem exists_psi_zero (hD : 1 ≤ D) : ∃ y : ℝ, √(D - 1) < y ∧ psi D y = 0 := by
  set z := √(D - 1) + 1 with hz
  have hs : 0 < dpsi D z := dpsi_pos hD (by linarith)
  set y₁ := z + |psi D z| / dpsi D z with hy₁
  have h1 : 0 ≤ psi D y₁ := by
    refine le_trans ?_ (tangent_le (hasDerivAt_psi D) (strictMono_dpsi hD).monotone z y₁)
    have e : dpsi D z * (y₁ - z) = |psi D z| := by rw [hy₁]; field_simp; ring
    rw [e]
    linarith [neg_abs_le (psi D z)]
  have h2 : √(D - 1) ≤ y₁ := by
    have : 0 ≤ |psi D z| / dpsi D z := by positivity
    linarith
  obtain ⟨y, hy, h3⟩ := intermediate_value_Icc h2 (continuous_psi D).continuousOn
    ⟨by rw [psi_y₀ hD]; norm_num, h1⟩
  refine ⟨y, lt_of_le_of_ne hy.1 fun h => ?_, h3⟩
  rw [← h, psi_y₀ hD] at h3
  norm_num at h3

theorem omega_mem (hD : 1 ≤ D) : √(D - 1) < omega D ∧ psi D (omega D) = 0 := by
  obtain ⟨y, hy, h1⟩ := exists_psi_zero hD
  have h0 : ∀ z, √(D - 1) < z → 0 < z := fun z hz => (sqrt_nonneg _).trans_lt hz
  have hset : {z : ℝ | √(D - 1) < z ∧ OmegaEq D z} = {y} := by
    ext z
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hz, h2⟩
      exact (strictMonoOn_psi hD).injOn (mem_Ici.2 hz.le) (mem_Ici.2 hy.le)
        (((omegaEq_iff hD (h0 z hz)).1 h2).trans h1.symm)
    · rintro rfl
      exact ⟨hy, (omegaEq_iff hD (h0 _ hy)).2 h1⟩
  have e : omega D = y := by rw [omega, hset, csInf_singleton]
  rw [e]
  exact ⟨hy, h1⟩

theorem omega_pos (hD : 1 ≤ D) : 0 < omega D := (sqrt_nonneg _).trans_lt (omega_mem hD).1

theorem omega_unique {D : ℝ} (hD : 1 ≤ D) :
    √(D - 1) < omega D ∧ ∀ y : ℝ, √(D - 1) < y → (OmegaEq D y ↔ y = omega D) := by
  obtain ⟨h1, h2⟩ := omega_mem hD
  refine ⟨h1, fun y hy => ?_⟩
  rw [omegaEq_iff hD ((sqrt_nonneg _).trans_lt hy)]
  constructor
  · intro h
    exact (strictMonoOn_psi hD).injOn (mem_Ici.2 hy.le) (mem_Ici.2 h1.le) (h.trans h2.symm)
  · rintro rfl
    exact h2

theorem psi_neg_iff (hD : 1 ≤ D) {y : ℝ} (hy : √(D - 1) ≤ y) : psi D y < 0 ↔ y < omega D := by
  obtain ⟨h1, h2⟩ := omega_mem hD
  rw [← (strictMonoOn_psi hD).lt_iff_lt (mem_Ici.2 hy) (mem_Ici.2 h1.le), h2]

theorem psi_one (y : ℝ) : psi 1 y = m y := by
  simp [psi, psiA, psiB]

theorem omega_one : omega 1 = gamma := by
  have h0 : √((1 : ℝ) - 1) < gamma := by simpa using gamma_pos
  refine (((omega_unique le_rfl).2 gamma h0).1 ((omegaEq_iff le_rfl gamma_pos).2 ?_)).symm
  rw [psi_one, m_gamma]

/-! ## The size of `ω(D)` -/

theorem sqrt_lt_omega (hD : 1 < D) : √D < omega D := by
  have hD0 : 0 < D := by linarith
  have h0 : √(D - 1) < √D := sqrt_lt_sqrt (by linarith) (by linarith)
  rw [← psi_neg_iff hD.le h0.le]
  -- `e = y ψ'' - D ψ'` increases from `0`
  have h1 : ∀ y, HasDerivAt (fun y => y * (psiA D * exp (y ^ 2 / 2)) - D * dpsi D y)
      (psiA D * exp (y ^ 2 / 2) * (y ^ 2 - (D - 1))) y := fun y => by
    refine (((hasDerivAt_id y).fun_mul ((hasDerivAt_exp_sq y).const_mul (psiA D))).fun_sub
      ((hasDerivAt_dpsi D y).const_mul D)).congr_deriv ?_
    simp only [id]
    ring
  have h2 : StrictMonoOn (fun y => y * (psiA D * exp (y ^ 2 / 2)) - D * dpsi D y) (Ici √(D - 1)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _)
      (continuous_iff_continuousAt.2 fun y => (h1 y).continuousAt).continuousOn fun y hy => by
        rw [interior_Ici] at hy
        rw [(h1 y).deriv]
        have h3 : D - 1 < y ^ 2 := by
          rw [← y₀_sq hD.le]
          exact pow_lt_pow_left₀ hy (sqrt_nonneg _) two_ne_zero
        exact mul_pos (mul_pos (psiA_pos hD.le) (exp_pos _)) (by linarith)
  have h3 := h2 (mem_Ici.2 le_rfl) (mem_Ici.2 h0.le) h0
  simp only at h3
  rw [psiA_mul_exp, dpsi_y₀] at h3
  -- at `√D`, `e = -y ψ`
  have hs : 0 < √D := sqrt_pos.2 hD0
  have h4 : √D ^ 2 = D := sq_sqrt hD0.le
  have h5 : √D * (psiA D * exp (√D ^ 2 / 2)) - D * dpsi D √D = -(√D * psi D √D) := by
    rw [psi, dpsi, m]
    linear_combination (psiA D * expInt √D + psiB D) * h4
  rw [h5] at h3
  have h6 : √D * psi D √D < 0 := by linarith
  by_contra h7
  linarith [mul_nonneg hs.le (not_lt.1 h7)]

theorem omega_lt_add (hD : 1 < D) : omega D < √(D - 1) + log 2 / √(D - 1) := by
  set c := √(D - 1) with hc
  have hc0 : 0 < c := sqrt_pos.2 (by linarith)
  have hl : 0 < log 2 := log_pos one_lt_two
  set z := c + log 2 / c with hz
  have hcz : c < z := by
    have : 0 < log 2 / c := by positivity
    linarith
  rw [← not_le]
  intro hle
  have hneg : ∀ y ∈ Ioo c z, psi D y < 0 := fun y hy =>
    (psi_neg_iff hD.le hy.1.le).2 (hy.2.trans_le hle)
  -- `ψ' ≥ c exp(c (y - c))`
  have h1 : ∀ y, HasDerivAt (fun y => dpsi D y * exp (-(c * (y - c))))
      ((psiA D * exp (y ^ 2 / 2) - c * dpsi D y) * exp (-(c * (y - c)))) y := fun y => by
    have h2 : HasDerivAt (fun y => exp (-(c * (y - c)))) (exp (-(c * (y - c))) * -(c * 1)) y :=
      ((((hasDerivAt_id y).sub_const c).const_mul c).fun_neg).exp
    refine ((hasDerivAt_dpsi D y).fun_mul h2).congr_deriv ?_
    ring
  have h2 : MonotoneOn (fun y => dpsi D y * exp (-(c * (y - c)))) (Icc c z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun y => (h1 y).continuousAt).continuousOn
      (fun y _ => (h1 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(h1 y).deriv]
    refine mul_nonneg ?_ (exp_pos _).le
    have h3 := hneg y hy
    have h4 : psi D y = y * dpsi D y - psiA D * exp (y ^ 2 / 2) := by rw [psi, dpsi, m]; ring
    have h5 := mul_le_mul_of_nonneg_right hy.1.le (dpsi_pos hD.le hy.1).le
    linarith
  have h3 : ∀ y ∈ Icc c z, c * exp (c * (y - c)) ≤ dpsi D y := fun y hy => by
    have h4 := h2 ⟨le_rfl, hcz.le⟩ hy hy.1
    simp only at h4
    rw [hc, dpsi_y₀, ← hc, sub_self, mul_zero, neg_zero, exp_zero, mul_one] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 (exp_pos (c * (y - c))).le
    rwa [mul_assoc (dpsi D y), ← exp_add, neg_add_cancel, exp_zero, mul_one] at h5
  -- `ψ ≥ exp(c (y - c)) - 2`, strictly
  have h4 : ∀ y, HasDerivAt (fun y => psi D y - exp (c * (y - c))) (dpsi D y - c * exp (c * (y - c))) y := fun y => by
    have h5 : HasDerivAt (fun y => exp (c * (y - c))) (exp (c * (y - c)) * (c * 1)) y :=
      (((hasDerivAt_id y).sub_const c).const_mul c).exp
    refine ((hasDerivAt_psi D y).fun_sub h5).congr_deriv ?_
    ring
  have h5 : MonotoneOn (fun y => psi D y - exp (c * (y - c))) (Icc c z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun y => (h4 y).continuousAt).continuousOn
      (fun y _ => (h4 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(h4 y).deriv]
    linarith [h3 y (Ioo_subset_Icc_self hy)]
  have h6 := h5 ⟨le_rfl, hcz.le⟩ ⟨hcz.le, le_rfl⟩ hcz.le
  simp only at h6
  have e1 : exp (c * (z - c)) = 2 := by
    rw [hz, add_sub_cancel_left, mul_div_cancel₀ _ hc0.ne', exp_log two_pos]
  rw [e1, sub_self, mul_zero, exp_zero, hc, psi_y₀ hD.le] at h6
  -- so `ψ(z) ≥ 0` and `z = ω`; the inequality `ψ'' > c ψ'` is strict before `z`
  have h7 : psi D z = 0 := le_antisymm (by
    rcases hle.lt_or_eq with h | h
    · exact ((psi_neg_iff hD.le hcz.le).2 h).le
    · rw [h]; exact (omega_mem hD.le).2.le) (by linarith)
  have h8 : ∀ y ∈ Icc c z, psi D y - exp (c * (y - c)) = -2 := fun y hy => by
    have a1 := h5 ⟨le_rfl, hcz.le⟩ hy hy.1
    have a2 := h5 hy ⟨hcz.le, le_rfl⟩ hy.2
    simp only at a1 a2
    rw [sub_self, mul_zero, exp_zero, hc, psi_y₀ hD.le, ← hc] at a1
    rw [e1, h7] at a2
    linarith
  -- a second point gives `ψ' = c exp`, then `ψ'' = c ψ'`, against `ψ < 0`
  set y := (c + z) / 2 with hy
  have hyI : y ∈ Ioo c z := ⟨by linarith, by linarith⟩
  have h9 : dpsi D y - c * exp (c * (y - c)) = 0 := by
    have a1 : HasDerivAt (fun y => psi D y - exp (c * (y - c))) 0 y :=
      (hasDerivAt_const y (-2 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hyI.1 hyI.2] with x hx
        exact h8 x (Ioo_subset_Icc_self hx))
    exact (h4 y).unique a1
  have h10 : (psiA D * exp (y ^ 2 / 2) - c * dpsi D y) * exp (-(c * (y - c))) = 0 := by
    have a2 : HasDerivAt (fun y => dpsi D y * exp (-(c * (y - c)))) 0 y :=
      (hasDerivAt_const y c).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hyI.1 hyI.2] with x hx
        have a3 : dpsi D x - c * exp (c * (x - c)) = 0 := by
          have a4 : HasDerivAt (fun y => psi D y - exp (c * (y - c))) 0 x :=
            (hasDerivAt_const x (-2 : ℝ)).congr_of_eventuallyEq (by
              filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx'
              exact h8 x' (Ioo_subset_Icc_self hx'))
          exact (h4 x).unique a4
        rw [sub_eq_zero.1 a3, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one])
    exact (h1 y).unique a2
  have h11 := (mul_eq_zero.1 h10).resolve_right (exp_pos _).ne'
  have h12 := hneg y hyI
  have h13 : psi D y = y * dpsi D y - psiA D * exp (y ^ 2 / 2) := by rw [psi, dpsi, m]; ring
  have h14 := mul_lt_mul_of_pos_right hyI.1 (dpsi_pos hD.le hyI.1)
  linarith

theorem omega_bounds {D : ℝ} (hD : 1 < D) :
    √D < omega D ∧ omega D < √(D - 1) + log 2 / √(D - 1) :=
  ⟨sqrt_lt_omega hD, omega_lt_add hD⟩

end HorizonPrices
