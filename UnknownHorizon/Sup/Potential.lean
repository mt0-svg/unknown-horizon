/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Sup.OneCoord
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section

/-!
# The potential of `n` coordinates and its passage to the inf-convolution

`Θ(z, w) = (∑ G(z_i, w)) / I(β)` with
`β = λ(n - 1)`. For every `S` some `z` minimizes `Θ(z, w) + ‖S - z‖` (sup norm); at a minimizer the
gradient of `Θ` has `ℓ¹` norm at most `1`, and this is all that the learner needs.
-/

open Real Finset Filter
open scoped Topology

namespace UnknownHorizon

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem neg_one_lt_sub_one (hn : 0 < n) : (-1 : ℝ) < (n : ℝ) - 1 := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  linarith

variable (n) in
/-- `β = λ(n - 1)`. -/
noncomputable def beta : ℝ := lam ((n : ℝ) - 1)

variable (n) in
theorem beta_pos : 0 < beta n := lam_pos (neg_one_lt_sub_one (NeZero.pos n))

variable (n) in
theorem m_beta : m (beta n) = n - 1 := m_lam (neg_one_lt_sub_one (NeZero.pos n))

variable (n) in
theorem expInt_beta_pos : 0 < expInt (beta n) := expInt_pos (beta_pos n)

/-- `Θ(z, w)`. -/
noncomputable def theta (z : Fin n → ℝ) (w : ℝ) : ℝ := (∑ i, pot (z i) w) / expInt (beta n)

theorem pot_abs (s w : ℝ) : pot |s| w = pot s w := by
  rw [pot, pot, ← m_abs (s / √w), abs_div, abs_of_nonneg (sqrt_nonneg w)]

theorem neg_sqrt_le_pot' (s w : ℝ) : -√w ≤ pot s w := by
  have h1 : -1 ≤ m (s / √w) := by
    have := neg_one_add_le_m (s / √w)
    have := sq_nonneg (s / √w)
    linarith
  have := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg w)
  rw [pot]
  linarith

/-- (14): `Θ(z, w) ≥ ‖z‖ - β √w`. -/
theorem norm_sub_le_theta (z : Fin n → ℝ) {w : ℝ} (hw : 0 < w) :
    ‖z‖ - beta n * √w ≤ theta z w := by
  have hη := expInt_beta_pos n
  have hσ : 0 < √w := sqrt_pos.2 hw
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [sub_le_iff_le_add, pi_norm_le_iff_of_nonempty]
  intro i
  rw [norm_eq_abs, ← sub_le_iff_le_add, theta, le_div_iff₀ hη]
  -- the coordinate `i`, by the tangent of `m` at `β`
  have h1 : √w * ((n : ℝ) - 1) + expInt (beta n) * (|z i| - beta n * √w) ≤ pot (z i) w := by
    have h2 := mul_le_mul_of_nonneg_left
      (tangent_le hasDerivAt_m strictMono_expInt.monotone (beta n) (|z i| / √w)) hσ.le
    rw [m_beta] at h2
    rw [← pot_abs, pot]
    refine le_trans (le_of_eq ?_) h2
    field_simp
  -- the others are at least `-√w`
  have h3 : pot (z i) w - ((n : ℝ) - 1) * √w ≤ ∑ j, pot (z j) w := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have h4 : ∑ j ∈ univ.erase i, -√w ≤ ∑ j ∈ univ.erase i, pot (z j) w :=
      sum_le_sum fun j _ => neg_sqrt_le_pot' _ _
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (NeZero.pos n)] at h4
    push_cast at h4
    linarith
  linarith

omit [NeZero n] in
theorem continuous_theta (w : ℝ) : Continuous fun z : Fin n → ℝ => theta z w := by
  unfold theta pot
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  exact continuous_const.mul (continuous_m.comp ((continuous_apply i).div_const _))

/-- A minimizer of `Θ(z, w) + ‖S - z‖`. -/
theorem exists_minimizer (S : Fin n → ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ z : Fin n → ℝ, ∀ z' : Fin n → ℝ, theta z w + ‖S - z‖ ≤ theta z' w + ‖S - z'‖ := by
  refine Continuous.exists_forall_le (f := fun z : Fin n → ℝ => theta z w + ‖S - z‖)
    ((continuous_theta w).add (continuous_const.sub continuous_id).norm) ?_
  refine tendsto_atTop_mono (f := fun z : Fin n → ℝ => ‖z‖ + -(beta n * √w)) (fun z => ?_)
    (tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop (E := Fin n → ℝ)))
  have := norm_sub_le_theta z hw
  have := norm_nonneg (S - z)
  linarith

/-- `x_i = -∂_i Θ(z, w)`. -/
noncomputable def grad (z : Fin n → ℝ) (w : ℝ) (i : Fin n) : ℝ :=
  expInt (z i / √w) / expInt (beta n)

omit [NeZero n] in
theorem hasDerivAt_theta (z g : Fin n → ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun t : ℝ => theta (z + t • g) w) (∑ i, grad z w i * g i) 0 := by
  have hσ : √w ≠ 0 := (sqrt_pos.2 hw).ne'
  have h1 : ∀ i ∈ (univ : Finset (Fin n)),
      HasDerivAt (fun t : ℝ => pot ((z + t • g) i) w) (expInt (z i / √w) * g i) 0 := by
    intro i _
    have h2 : HasDerivAt (fun t : ℝ => (z i + t * g i) / √w) (g i / √w) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (g i)).const_add (z i)).div_const √w
      simpa using this
    have h3 := ((hasDerivAt_m ((z i + 0 * g i) / √w)).comp (0 : ℝ) h2).const_mul √w
    refine h3.congr_deriv ?_
    rw [zero_mul, add_zero]
    field_simp
  have h4 := (HasDerivAt.fun_sum h1).div_const (expInt (beta n))
  refine h4.congr_deriv ?_
  rw [sum_div]
  exact sum_congr rfl fun i _ => by rw [grad]; ring

omit [NeZero n] in
/-- At a minimizer the gradient has dual norm at most `1`. -/
theorem neg_norm_le_grad {S z : Fin n → ℝ} {w : ℝ} (hw : 0 < w)
    (hz : ∀ z' : Fin n → ℝ, theta z w + ‖S - z‖ ≤ theta z' w + ‖S - z'‖) (g : Fin n → ℝ) :
    -‖g‖ ≤ ∑ i, grad z w i * g i := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_theta z g hw)
  have h2 : Tendsto (fun t : ℝ => t⁻¹ • (theta (z + (0 + t) • g) w - theta (z + (0 : ℝ) • g) w))
      (𝓝[>] 0) (𝓝 (∑ i, grad z w i * g i)) :=
    h1.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  refine ge_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have h3 := hz (z + t • g)
  have h4 : ‖S - (z + t • g)‖ ≤ ‖S - z‖ + t * ‖g‖ := by
    have e : S - (z + t • g) = (S - z) - t • g := by module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_of_nonneg ht.le]
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht]
  linarith

omit [NeZero n] in
/-- The `ℓ¹` norm of the gradient at a minimizer. -/
theorem sum_abs_grad_le {S z : Fin n → ℝ} {w : ℝ} (hw : 0 < w)
    (hz : ∀ z' : Fin n → ℝ, theta z w + ‖S - z‖ ≤ theta z' w + ‖S - z'‖) :
    ∑ i, |grad z w i| ≤ 1 := by
  set g : Fin n → ℝ := fun i => if 0 ≤ grad z w i then -1 else 1 with hg
  have h1 := neg_norm_le_grad hw hz g
  have h2 : ‖g‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    simp only [hg]
    split_ifs <;> simp
  have h3 : ∑ i, grad z w i * g i = -∑ i, |grad z w i| := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hg]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  linarith

/-- The coordinates of a minimizer. -/
theorem abs_minimizer_le {S z : Fin n → ℝ} {w : ℝ} (hw : 0 < w)
    (hz : ∀ z' : Fin n → ℝ, theta z w + ‖S - z‖ ≤ theta z' w + ‖S - z'‖) (i : Fin n) :
    |z i| ≤ beta n * √w := by
  have hσ : 0 < √w := sqrt_pos.2 hw
  have hη := expInt_beta_pos n
  have h1 : |grad z w i| ≤ 1 :=
    (single_le_sum (f := fun i => |grad z w i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (sum_abs_grad_le hw hz)
  rw [grad, abs_div, abs_of_pos hη, div_le_one hη] at h1
  have h2 : expInt (|z i| / √w) ≤ expInt (beta n) := by
    refine le_trans (le_of_eq ?_) h1
    rcases le_total 0 (z i) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (expInt_nonneg (div_nonneg h hσ.le))]
    · rw [abs_of_nonpos h, neg_div, expInt_neg]
      rw [abs_of_nonpos]
      have := expInt_nonneg (div_nonneg (neg_nonneg.2 h) hσ.le)
      rw [neg_div, expInt_neg] at this
      linarith
  rw [← div_le_iff₀ hσ]
  exact strictMono_expInt.le_iff_le.1 h2

omit [NeZero n] in
/-- The constant of the logarithm is that of the statement. -/
theorem logConst_eq : logConst n = n * coordConst (beta n) / expInt (beta n) := by
  rw [logConst, coordConst, beta]
  ring

/-- **One step**, for `n` coordinates. -/
theorem theta_step {z g : Fin n → ℝ} {w a : ℝ} (hw : 1 ≤ w) (hz : ∀ i, |z i| ≤ beta n * √w)
    (hg : ∀ i, |g i| ≤ a) (ha : a ≤ 1) :
    theta (z + g) (w + a ^ 2) ≤ theta z w + ∑ i, grad z w i * g i
      + logConst n * log ((w + a ^ 2) / w) := by
  have hη := expInt_beta_pos n
  have h1 : ∑ i, pot ((z + g) i) (w + a ^ 2) ≤ ∑ i, (pot (z i) w + expInt (z i / √w) * g i
      + coordConst (beta n) * log ((w + a ^ 2) / w)) :=
    sum_le_sum fun i _ => pot_le_step (beta_pos n).le hw (hz i) (hg i) ha
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := div_le_div_of_nonneg_right h1 hη.le
  rw [logConst_eq]
  refine h2.trans (le_of_eq ?_)
  rw [add_div, add_div, sum_div]
  have h3 : ∑ i, expInt (z i / √w) * g i / expInt (beta n) = ∑ i, grad z w i * g i :=
    sum_congr rfl fun i _ => by rw [grad]; ring
  rw [← sum_div] at h3 ⊢
  rw [h3, theta, sum_div, ← sum_div]
  ring

end UnknownHorizon
