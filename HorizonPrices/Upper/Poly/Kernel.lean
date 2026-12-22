/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-!
# Averages of a function by a polynomial kernel

For `F` continuous with bounded support on `ℝ^k`, the mean `∫ F(t - z) c(z)^n dz / ∫ c^n`, with `c(z) = 1 - κ ∑ z_i²` and the
integral of `c^n` over a ball where `c ≥ 0`, is a polynomial in `t` on a given ball, and it concentrates at `z = 0` for `n`
large (`exists_average`). What is used of the mean afterwards: it is linear, nonnegative and normalized.
-/

open Finset MeasureTheory Filter Metric
open scoped Topology

namespace HorizonPrices

variable {k : ℕ}

/-- The value at `u`, a morphism of rings. -/
def evalHom (u : Fin k → ℝ) : C(Fin k → ℝ, ℝ) →+* ℝ where
  toFun g := g u
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The integral in `u` of a polynomial in `t` whose coefficients are continuous functions of `u` is a polynomial in `t`. -/
theorem exists_poly_integral {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F)
    (G : MvPolynomial (Fin k) C(Fin k → ℝ, ℝ)) :
    ∃ p : MvPolynomial (Fin k) ℝ, ∀ t, MvPolynomial.eval t p = ∫ u, F u * MvPolynomial.eval₂ (evalHom u) t G := by
  refine ⟨∑ d ∈ G.support, MvPolynomial.monomial d (∫ u, F u * G.coeff d u), fun t => ?_⟩
  have h : ∀ u, F u * MvPolynomial.eval₂ (evalHom u) t G
      = ∑ d ∈ G.support, F u * G.coeff d u * ∏ i ∈ d.support, t i ^ d i := fun u => by
    rw [MvPolynomial.eval₂_eq, mul_sum]
    exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
  have hi : ∀ d ∈ G.support, Integrable fun u => F u * G.coeff d u * ∏ i ∈ d.support, t i ^ d i := fun d _ =>
    ((hF.mul (G.coeff d).continuous).integrable_of_hasCompactSupport hs.mul_right).mul_const _
  simp only [h]
  rw [integral_finsetSum _ hi, map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, integral_mul_const]
  rfl

/-- `1 - κ ∑ z_i²`. -/
noncomputable def cap (κ : ℝ) (z : Fin k → ℝ) : ℝ := 1 - κ * ∑ i, z i ^ 2

theorem continuous_cap (κ : ℝ) : Continuous (cap (k := k) κ) :=
  continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))

/-- `(1 - κ ∑ (t_i - u_i)²)^n` as a polynomial in `t`. -/
noncomputable def capPoly (k : ℕ) (κ : ℝ) (n : ℕ) : MvPolynomial (Fin k) C(Fin k → ℝ, ℝ) :=
  (1 - MvPolynomial.C (ContinuousMap.const _ κ)
    * ∑ i, (MvPolynomial.X i - MvPolynomial.C ⟨fun u => u i, continuous_apply i⟩) ^ 2) ^ n

theorem eval_capPoly (κ : ℝ) (n : ℕ) (t u : Fin k → ℝ) :
    MvPolynomial.eval₂ (evalHom u) t (capPoly k κ n) = cap κ (t - u) ^ n := by
  rw [← MvPolynomial.coe_eval₂Hom, capPoly, cap]
  simp only [map_pow, map_sub, map_mul, map_sum, map_one, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, Pi.sub_apply]
  rfl

theorem norm_continuous : Continuous fun z : Fin k → ℝ => ‖z‖ := continuous_norm

/-- A polynomial that is, on the ball of radius `ρ₀`, a mean of the values of `F` near the point. -/
theorem exists_average [NeZero k] (F : C(Fin k → ℝ, ℝ)) {ρ₂ : ℝ} (hF : ∀ u, ρ₂ < ‖u‖ → F u = 0) (ρ₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (p : MvPolynomial (Fin k) ℝ) (A : C(Fin k → ℝ, ℝ) →ₗ[ℝ] ℝ), (∀ g : C(Fin k → ℝ, ℝ), (∀ z, 0 ≤ g z) → 0 ≤ A g) ∧
      A 1 = 1 ∧ A ⟨fun z => ‖z‖, continuous_norm⟩ ≤ ε ∧
      ∀ t, ‖t‖ ≤ ρ₀ → MvPolynomial.eval t p = A ⟨fun z => F (t - z), F.continuous.comp (continuous_const.sub continuous_id)⟩ := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  set ρ := |ρ₀| + |ρ₂| + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  set κ := 1 / (k * ρ ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set s := closedBall (0 : Fin k → ℝ) ρ with hs
  have hsc : IsCompact s := isCompact_closedBall _ _
  -- the kernel on the ball
  have w0 : cap κ (0 : Fin k → ℝ) = 1 := by simp [cap]
  have w1 : ∀ z ∈ s, 0 ≤ cap κ z := fun z hz => by
    have h1 : ∀ i, z i ^ 2 ≤ ρ ^ 2 := fun i => by
      have h2 := (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.1 hz)
      rw [Real.norm_eq_abs] at h2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h2 : ∑ i, z i ^ 2 ≤ k * ρ ^ 2 := (sum_le_sum fun i _ => h1 i).trans (by simp)
    have h3 := mul_le_mul_of_nonneg_left h2 hκ0.le
    rw [hκ, one_div_mul_cancel (by positivity)] at h3
    rw [cap]
    linarith
  have w2 : ∀ z ∈ s, z ≠ 0 → cap κ z < cap κ (0 : Fin k → ℝ) := fun z _ hz => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    have h1 : 0 < ∑ i, z i ^ 2 := sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ i, by
      have : z i ≠ 0 := hi
      positivity⟩
    rw [w0, cap]
    linarith [mul_pos hκ0 h1]
  have h0 : (0 : Fin k → ℝ) ∈ closure (interior s) :=
    subset_closure (interior_mono ball_subset_closedBall (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hρ0))
  have peak : ∀ g : (Fin k → ℝ) → ℝ, Continuous g →
      Tendsto (fun n : ℕ => (∫ z in s, cap κ z ^ n)⁻¹ • ∫ z in s, cap κ z ^ n • g z) atTop (𝓝 (g 0)) := fun g hg =>
    tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn hsc (continuous_cap κ).continuousOn w2 w1
      (by rw [w0]; exact one_pos) h0 hg.continuousOn
  -- the exponent
  have p1 := peak (fun z => ‖z‖) continuous_norm
  have p2 := peak (fun _ => 1) continuous_const
  rw [norm_zero] at p1
  obtain ⟨n, hn1, hn2⟩ := ((p1.eventually_lt_const hε).and (p2.eventually_const_lt zero_lt_one)).exists
  set Z := ∫ z in s, cap κ z ^ n with hZ
  have hint : ∀ g : C(Fin k → ℝ, ℝ), IntegrableOn (fun z => cap κ z ^ n * g z) s := fun g =>
    (((continuous_cap κ).pow n).mul g.continuous).continuousOn.integrableOn_compact hsc
  let A : C(Fin k → ℝ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => Z⁻¹ * ∫ z in s, cap κ z ^ n * g z
      map_add' := fun g g' => by
        rw [← mul_add, ← integral_add (hint g) (hint g')]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)
      map_smul' := fun a g => by
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm, ← integral_const_mul a]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm (cap κ z ^ n) a (g z)) }
  have hA : ∀ g, A g = Z⁻¹ * ∫ z in s, cap κ z ^ n * g z := fun g => rfl
  have hZ0 : 0 ≤ Z := setIntegral_nonneg hsc.measurableSet fun z hz => pow_nonneg (w1 z hz) n
  -- the polynomial
  have hFs : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall (0 : Fin k → ℝ) ρ₂) fun u hu =>
    hF u (by rwa [mem_closedBall_zero_iff, not_le] at hu)
  obtain ⟨p, hp⟩ := exists_poly_integral F.continuous hFs (capPoly k κ n)
  refine ⟨MvPolynomial.C Z⁻¹ * p, A, fun g hg => ?_, ?_, ?_, fun t ht => ?_⟩
  · exact mul_nonneg (inv_nonneg.2 hZ0) (setIntegral_nonneg hsc.measurableSet fun z hz =>
      mul_nonneg (pow_nonneg (w1 z hz) n) (hg z))
  · have h1 : Z ≠ 0 := fun h => by
      simp only [h, inv_zero, zero_smul, lt_self_iff_false] at hn2
    have h2 : ∫ z in s, cap κ z ^ n * (1 : C(Fin k → ℝ, ℝ)) z = Z := by
      rw [hZ]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_one _)
    rw [hA, h2, inv_mul_cancel₀ h1]
  · exact hn1.le
  · rw [map_mul, MvPolynomial.eval_C, hp, hA]
    congr 1
    simp only [eval_capPoly]
    have h1 := integral_sub_left_eq_self (fun z => F (t - z) * cap κ z ^ n) volume t
    simp only [sub_sub_cancel] at h1
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
    · exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    · have h2 : ρ < ‖z‖ := by rwa [hs, mem_closedBall_zero_iff, not_le] at hz
      have h3 : ‖z‖ ≤ ‖t - z‖ + ‖t‖ := by
        have := norm_sub_norm_le z t
        rw [norm_sub_rev] at this
        linarith
      have h4 : F (t - z) = 0 := hF _ (by linarith [le_abs_self ρ₀, le_abs_self ρ₂])
      exact mul_eq_zero_of_right _ h4

end HorizonPrices
