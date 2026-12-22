/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Price
public import UnknownHorizon.Sup.Potential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The upper bound for `ℓ¹`: `C(ℓ¹ⁿ) ≤ λ(n - 1)`

A form on `ℓ¹ⁿ` is given by its values `coord f` on the basis, and its
norm is the largest of them. The learner plays minus the gradient of `Θ` at a minimizer of
`Θ(z, w) + ‖S - z‖`.
-/

open Real Finset Filter

namespace UnknownHorizon

/-! ## From a bound with a logarithm to `Achieves` -/

/-- A learner with `R_T ≤ C √(1 + V_T) + A log(1 + V_T) + B` achieves `C`. -/
theorem achieves_of_log {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C A B : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) {x : Learner (StrongDual ℝ X) X} (hx : x.InBall)
    (hR : ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
      regret x g T ≤ C * √(1 + energy g T) + A * log (1 + energy g T) + B) : Achieves X C := by
  refine ⟨x, hx, fun T => (C + B + A * log 2) + A * log T, ?_, fun g hg T => ?_⟩
  · have hT : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlog : (fun T : ℕ => log T) =o[atTop] fun T : ℕ => √(T : ℝ) := by
      have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto hT
      simpa only [Function.comp_def, ← sqrt_eq_rpow] using this
    refine Asymptotics.IsLittleO.add ?_ (hlog.const_mul_left A)
    refine Asymptotics.isLittleO_const_left.2 (Or.inr ?_)
    refine (tendsto_sqrt_atTop.comp hT).congr fun T => ?_
    simp [abs_of_nonneg (sqrt_nonneg _)]
  · have h := hR g hg T
    have hV0 : 0 ≤ energy g T := sum_nonneg fun t _ => sq_nonneg _
    have hV : energy g T ≤ T := by
      have : energy g T ≤ ∑ t ∈ range T, (1 : ℝ) :=
        sum_le_sum fun t _ => pow_le_one₀ (norm_nonneg _) (hg t)
      simpa using this
    have h1 : √(1 + energy g T) ≤ √T + 1 := by
      rw [sqrt_le_left (by positivity)]
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      nlinarith [sq_sqrt hT0, sqrt_nonneg (T : ℝ)]
    have h2 : log (1 + energy g T) ≤ log 2 + log T := by
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · simp [energy, log_nonneg]
      · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
        rw [← log_mul (by norm_num) (by positivity)]
        exact log_le_log (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 hC
    have h4 := mul_le_mul_of_nonneg_left h2 hA
    linarith

/-! ## The dual of `ℓ¹` -/

section Coord

variable {n : ℕ}

/-- The values of a form on the basis. -/
noncomputable def coord (f : StrongDual ℝ (L1Space n)) (i : Fin n) : ℝ :=
  f (WithLp.toLp 1 (Pi.single i 1))

theorem apply_eq_sum (f : StrongDual ℝ (L1Space n)) (x : L1Space n) :
    f x = ∑ i, x i * coord f i := by
  have h : x = ∑ i, x i • (WithLp.toLp 1 (Pi.single i 1) : L1Space n) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul, coord]

theorem abs_coord_le (f : StrongDual ℝ (L1Space n)) (i : Fin n) : |coord f i| ≤ ‖f‖ := by
  have h := f.le_opNorm (WithLp.toLp 1 (Pi.single i 1))
  have h1 : ‖(WithLp.toLp 1 (Pi.single i 1) : L1Space n)‖ = 1 := by
    rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
  rwa [h1, mul_one] at h

theorem norm_le_coord (f : StrongDual ℝ (L1Space n)) : ‖f‖ ≤ ‖coord f‖ := by
  refine f.opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [apply_eq_sum, PiLp.norm_eq_of_L1, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (coord f) i) (norm_nonneg _)

/-- The dual norm of `ℓ¹ⁿ` is the largest coordinate: `‖coord f‖ = max_i |coord f i|`. -/
theorem norm_eq_coord (f : StrongDual ℝ (L1Space n)) : ‖f‖ = ‖coord f‖ :=
  le_antisymm (norm_le_coord f) ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 (abs_coord_le f))

theorem coord_sum (g : ℕ → StrongDual ℝ (L1Space n)) (T : ℕ) :
    coord (∑ t ∈ range T, g t) = ∑ t ∈ range T, coord (g t) := by
  funext i
  simp [coord, Finset.sum_apply]

end Coord

/-! ## The learner -/

section Learner

variable {n : ℕ} [NeZero n]

/-- A learner of `ℓ¹` in dimension `n ≥ 1`, adaptive to `V_T = ∑ ‖g_t‖²`, where the dual
norm `‖g_t‖` is the largest coordinate. -/
theorem l1_upper (n : ℕ) [NeZero n] :
    ∃ x : Learner (StrongDual ℝ (L1Space n)) (L1Space n), x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ (L1Space n), (∀ t, ‖g t‖ ≤ 1) → ∀ T : ℕ,
        regret x g T ≤ lam (n - 1) * √(1 + energy g T) + logConst n * log (1 + energy g T)
          - n / expInt (lam (n - 1)) := by
  have hmin : ∀ (S : Fin n → ℝ) (w : ℝ), ∃ z : Fin n → ℝ, 0 < w →
      ∀ z' : Fin n → ℝ, theta z w + ‖S - z‖ ≤ theta z' w + ‖S - z'‖ := fun S w => by
    by_cases hw : 0 < w
    · obtain ⟨z, hz⟩ := exists_minimizer S hw
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose z hz using hmin
  -- the potential
  set F : (Fin n → ℝ) → ℝ → ℝ := fun S w => theta (z S w) w + ‖S - z S w‖ with hF
  have hpos : ∀ (t : ℕ) (past : Fin t → StrongDual ℝ (L1Space n)), 0 < 1 + ∑ i, ‖past i‖ ^ 2 :=
    fun t past => by positivity
  refine ⟨fun t past => WithLp.toLp 1 fun i =>
    -grad (z (coord (∑ j, past j)) (1 + ∑ j, ‖past j‖ ^ 2)) (1 + ∑ j, ‖past j‖ ^ 2) i,
    fun t past => ?_, fun g hg T => ?_⟩
  · rw [PiLp.norm_eq_of_L1]
    simpa using sum_abs_grad_le (hpos t past) (hz _ _ (hpos t past))
  set S : ℕ → Fin n → ℝ := fun t => ∑ s ∈ range t, coord (g s) with hS
  set W : ℕ → ℝ := fun t => 1 + energy g t with hW
  have hW1 : ∀ t, 1 ≤ W t := fun t => by
    have : 0 ≤ energy g t := sum_nonneg fun s _ => sq_nonneg _
    simp only [hW]; linarith
  have hW0 : ∀ t, 0 < W t := fun t => by linarith [hW1 t]
  have hWs : ∀ t, W (t + 1) = W t + ‖g t‖ ^ 2 := fun t => by
    simp only [hW, energy, sum_range_succ]; ring
  -- what the learner pays
  have hpay : ∀ t, g t (WithLp.toLp 1 fun i =>
      -grad (z (coord (∑ j : Fin t, g j)) (1 + ∑ j : Fin t, ‖g j‖ ^ 2))
        (1 + ∑ j : Fin t, ‖g j‖ ^ 2) i) = -∑ i, grad (z (S t) (W t)) (W t) i * coord (g t) i := by
    intro t
    rw [Fin.sum_univ_eq_sum_range (fun j => g j) t,
      Fin.sum_univ_eq_sum_range (fun j => ‖g j‖ ^ 2) t, coord_sum, apply_eq_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp only [hS, hW, energy]; ring
  have hstep : ∀ t, F (S (t + 1)) (W (t + 1)) ≤ F (S t) (W t)
      + ∑ i, grad (z (S t) (W t)) (W t) i * coord (g t) i
      + logConst n * (log (W (t + 1)) - log (W t)) := by
    intro t
    have h1 := hz (S (t + 1)) (W (t + 1)) (hW0 _) (z (S t) (W t) + coord (g t))
    have h2 := theta_step (z := z (S t) (W t)) (g := coord (g t)) (hW1 t)
      (abs_minimizer_le (hW0 t) (hz (S t) (W t) (hW0 t))) (abs_coord_le (g t)) (hg t)
    rw [← hWs t, log_div (hW0 _).ne' (hW0 _).ne'] at h2
    have e : S (t + 1) - (z (S t) (W t) + coord (g t)) = S t - z (S t) (W t) := by
      simp only [hS, sum_range_succ]; abel
    rw [e] at h1
    simp only [hF]
    linarith
  have hsum : ∀ T, -∑ t ∈ range T, ∑ i, grad (z (S t) (W t)) (W t) i * coord (g t) i
      + F (S T) (W T) ≤ F (S 0) (W 0) + logConst n * log (W T) := by
    intro T
    induction T with
    | zero => simp [hW, energy]
    | succ t ih =>
      have := hstep t
      rw [sum_range_succ]
      linarith
  have hη := expInt_beta_pos n
  have h0 : F (S 0) (W 0) ≤ -(n / expInt (beta n)) := by
    have h1 := hz (S 0) (W 0) (hW0 0) 0
    have e1 : S 0 = 0 := by simp [hS]
    have e2 : W 0 = 1 := by simp [hW, energy]
    have e3 : theta (0 : Fin n → ℝ) 1 = -(n / expInt (beta n)) := by
      simp [theta, pot, neg_div]
    simp only [hF]
    refine h1.trans (le_of_eq ?_)
    rw [e1, e2, e3]
    simp
  have hT : ‖∑ t ∈ range T, g t‖ - beta n * √(W T) ≤ F (S T) (W T) := by
    have h1 := norm_sub_le_theta (z (S T) (W T)) (hW0 T)
    have h2 := norm_le_coord (∑ t ∈ range T, g t)
    rw [coord_sum] at h2
    have h3 : ‖S T‖ ≤ ‖S T - z (S T) (W T)‖ + ‖z (S T) (W T)‖ := by
      have := norm_add_le (S T - z (S T) (W T)) (z (S T) (W T))
      rwa [sub_add_cancel] at this
    simp only [hF]
    linarith
  have h4 := hsum T
  have h5 : regret (fun t past => WithLp.toLp 1 fun i =>
      -grad (z (coord (∑ j, past j)) (1 + ∑ j, ‖past j‖ ^ 2)) (1 + ∑ j, ‖past j‖ ^ 2) i) g T
      = -∑ t ∈ range T, ∑ i, grad (z (S t) (W t)) (W t) i * coord (g t) i
        + ‖∑ t ∈ range T, g t‖ := by
    rw [regret, sum_congr rfl fun t _ => hpay t, sum_neg_distrib]
  refine h5.le.trans ?_
  have e1 : lam ((n : ℝ) - 1) = beta n := rfl
  have e2 : 1 + energy g T = W T := rfl
  rw [e1, e2]
  have fin : ∀ {P N' FT F0 A B' D : ℝ}, -P + FT ≤ F0 + B' → F0 ≤ -D → N' - A ≤ FT →
      -P + N' ≤ A + B' - D := by
    intros
    linarith
  exact fin h4 h0 hT

theorem logConst_nonneg (n : ℕ) [NeZero n] : 0 ≤ logConst n := by
  have h1 := expInt_beta_pos n
  have h2 := beta_pos n
  rw [logConst_eq, coordConst]
  positivity

theorem l1_achieves (n : ℕ) [NeZero n] : Achieves (L1Space n) (lam (n - 1)) := by
  obtain ⟨x, hx, hR⟩ := l1_upper n
  exact achieves_of_log (B := -(n / expInt (lam (n - 1)))) (beta_pos n).le (logConst_nonneg n) hx
    fun g hg T => (hR g hg T).trans (by linarith)

/-- The same upper bound, for the price. -/
theorem price_l1_le (n : ℕ) [NeZero n] : price (L1Space n) ≤ (lam (n - 1) : EReal) :=
  price_le (l1_achieves n)

end Learner

end UnknownHorizon
