/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.DefsGeneral
public import UnknownHorizon.Sup.Potential
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-!
# The upper bound `β_k / 2` for `k` experts

The learner plays minus the gradient of `Θ` at a minimizer of
`Θ(z, w) + max_i (z_i - S_i)`, where `Θ(z, w) = (1/η) ∑ (√w m(z_i/√w) - a z_i)`, `t = β/(k - 1)`, `a = I(t)` and
`η = I(β) + a`. The losses are `2 ℓ - 1`, and the clock moves by `1`.
-/

-- the statements use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter
open scoped Topology

namespace UnknownHorizon

variable {k : ℕ}

/-! ## The constant -/

theorem expertBetaEq_iff (b : ℝ) : ExpertBetaEq k b ↔ m b + (k - 1) * m (b / (k - 1)) = 0 := Iff.rfl

theorem one_le_sub_one (hk : 2 ≤ k) : (1 : ℝ) ≤ (k : ℝ) - 1 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem betaEq_strictMonoOn (hk : 2 ≤ k) :
    StrictMonoOn (fun b : ℝ => m b + (k - 1) * m (b / (k - 1))) (Set.Ici 0) := fun x hx y hy hxy => by
  have h0 := one_le_sub_one hk
  have h1 := strictMonoOn_m hx hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have h2 : m (x / (k - 1)) < m (y / (k - 1)) :=
    strictMonoOn_m (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) (by gcongr)
  have h3 := mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < k - 1)
  simp only
  linarith

theorem expertBeta_mem (hk : 2 ≤ k) : 0 < expertBeta k ∧ ExpertBetaEq k (expertBeta k) := by
  have h0 := one_le_sub_one hk
  have hk0 : (2 : ℝ) ≤ k := by linarith
  obtain ⟨y, ⟨h1, _⟩, h3⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * k)
    (f := fun b : ℝ => m b + (k - 1) * m (b / (k - 1)))
    (continuous_m.add (continuous_const.mul (continuous_m.comp (continuous_id.div_const _)))).continuousOn
    (show (0 : ℝ) ∈ _ from ⟨by simp only [zero_div, m_zero]; linarith, by
      have e1 := neg_one_add_le_m (2 * (k : ℝ))
      have e2 := mul_le_mul_of_nonneg_left (neg_one_add_le_m (2 * (k : ℝ) / (k - 1))) (by linarith : (0 : ℝ) ≤ k - 1)
      have e3 : 0 ≤ ((k : ℝ) - 1) * ((2 * (k : ℝ) / (k - 1)) ^ 2 / 2) := by positivity
      have e4 : (k : ℝ) * 2 ≤ k * k := mul_le_mul_of_nonneg_left hk0 (by linarith)
      linarith⟩)
  have hy : 0 < y := lt_of_le_of_ne h1 fun h => by
    rw [← h] at h3
    simp only [zero_div, m_zero] at h3
    linarith
  have hset : {b : ℝ | 0 < b ∧ ExpertBetaEq k b} = {y} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hz'⟩
      exact (betaEq_strictMonoOn hk).injOn (Set.mem_Ici.2 hz.le) (Set.mem_Ici.2 hy.le)
        (((expertBetaEq_iff z).1 hz').trans h3.symm)
    · rintro rfl
      exact ⟨hy, (expertBetaEq_iff _).2 h3⟩
  have e : expertBeta k = y := by rw [expertBeta, hset, csInf_singleton]
  rw [e]
  exact ⟨hy, (expertBetaEq_iff y).2 h3⟩

theorem expertBeta_unique {k : ℕ} (hk : 2 ≤ k) :
    0 < expertBeta k ∧ ∀ b : ℝ, 0 < b → (ExpertBetaEq k b ↔ b = expertBeta k) := by
  refine ⟨(expertBeta_mem hk).1, fun b hb => ⟨fun h => ?_, ?_⟩⟩
  · exact (betaEq_strictMonoOn hk).injOn (Set.mem_Ici.2 hb.le) (Set.mem_Ici.2 (expertBeta_mem hk).1.le)
      (((expertBetaEq_iff b).1 h).trans ((expertBetaEq_iff _).1 (expertBeta_mem hk).2).symm)
  · rintro rfl
    exact (expertBeta_mem hk).2

theorem expertBeta_two : expertBeta 2 = gamma := by
  refine (((expertBeta_unique le_rfl).2 gamma gamma_pos).1 ((expertBetaEq_iff _).2 ?_)).symm
  have e : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [e, div_one, m_gamma]
  norm_num

theorem expertBeta_le {k : ℕ} (hk : 2 ≤ k) : expertBeta k ≤ lam (k - 1) := by
  have h0 := one_le_sub_one hk
  obtain ⟨h1, h2⟩ := expertBeta_mem hk
  rw [expertBetaEq_iff] at h2
  by_contra h
  rw [not_le, lam_lt_iff (by linarith) h1.le] at h
  have h3 := neg_one_add_le_m (expertBeta k / (k - 1))
  have h4 : -1 ≤ m (expertBeta k / (k - 1)) := by linarith [sq_nonneg (expertBeta k / ((k : ℝ) - 1))]
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ k - 1)
  linarith

/-! ## The potential -/

variable (k) in
/-- `a = I(β/(k - 1))`. -/
noncomputable def tilt : ℝ := expInt (expertBeta k / (k - 1))

variable (k) in
/-- `η = I(β) + a`. -/
noncomputable def slopeSum : ℝ := expInt (expertBeta k) + tilt k

/-- `Θ(z, w) = (1/η) ∑ (√w m(z_i/√w) - a z_i)`. -/
noncomputable def thetaE (z : Fin k → ℝ) (w : ℝ) : ℝ := (∑ i, (pot (z i) w - tilt k * z i)) / slopeSum k

/-- `p_i = -∂_i Θ(z, w)`. -/
noncomputable def playE (z : Fin k → ℝ) (w : ℝ) (i : Fin k) : ℝ := (tilt k - expInt (z i / √w)) / slopeSum k

theorem tilt_pos (hk : 2 ≤ k) : 0 < tilt k :=
  expInt_pos (div_pos (expertBeta_mem hk).1 (by linarith [one_le_sub_one hk]))

theorem slopeSum_pos (hk : 2 ≤ k) : 0 < slopeSum k := add_pos (expInt_pos (expertBeta_mem hk).1) (tilt_pos hk)

theorem pot_tangent (y s : ℝ) {w : ℝ} (hw : 0 < w) : √w * m y + expInt y * (s - y * √w) ≤ pot s w := by
  have hσ : 0 < √w := sqrt_pos.2 hw
  have h2 := mul_le_mul_of_nonneg_left (tangent_le hasDerivAt_m strictMono_expInt.monotone y (s / √w)) hσ.le
  rw [pot]
  refine le_trans (le_of_eq ?_) h2
  field_simp

/-- The potential is above the lead of an expert: `Θ(z, w) ≥ -z_i - β √w`. -/
theorem neg_sub_le_thetaE (hk : 2 ≤ k) (z : Fin k → ℝ) {w : ℝ} (hw : 0 < w) (i : Fin k) :
    -z i - expertBeta k * √w ≤ thetaE z w := by
  have h0 := one_le_sub_one hk
  have hb := (expertBetaEq_iff _).1 (expertBeta_mem hk).2
  set b := expertBeta k with hbdef
  set t := b / ((k : ℝ) - 1) with ht
  have htb : ((k : ℝ) - 1) * t = b := mul_div_cancel₀ _ (by linarith)
  rw [thetaE, le_div_iff₀ (slopeSum_pos hk)]
  have h1 : √w * m b + expInt b * (-z i - b * √w) - tilt k * z i ≤ pot (z i) w - tilt k * z i := by
    have h2 := pot_tangent b (-z i) hw
    rw [← pot_abs, abs_neg, pot_abs] at h2
    linarith
  have h3 : ∑ j ∈ univ.erase i, (√w * m t - tilt k * (t * √w)) ≤ ∑ j ∈ univ.erase i, (pot (z j) w - tilt k * z j) :=
    sum_le_sum fun j _ => by
      have h2 := pot_tangent t (z j) hw
      have e : expInt t = tilt k := rfl
      rw [e] at h2
      linarith
  rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h3
  rw [← add_sum_erase _ _ (mem_univ i)]
  have e1 : ((k : ℝ) - 1) * (√w * m t - tilt k * (t * √w)) = √w * (((k : ℝ) - 1) * m t) - tilt k * (b * √w) := by
    rw [← htb]; ring
  have e2 : √w * m b + √w * (((k : ℝ) - 1) * m t) = 0 := by rw [← mul_add, hb, mul_zero]
  have e3 : (-z i - b * √w) * slopeSum k = expInt b * (-z i - b * √w) + tilt k * (-z i - b * √w) := by
    rw [slopeSum]; ring
  rw [e1] at h3
  rw [e3]
  linarith

theorem continuous_thetaE (w : ℝ) : Continuous fun z : Fin k → ℝ => thetaE z w := by
  unfold thetaE pot
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  exact (continuous_const.mul (continuous_m.comp ((continuous_apply i).div_const _))).sub
    (continuous_const.mul (continuous_apply i))

/-- `Θ` grows faster than the norm. -/
theorem exists_le_thetaE (hk : 2 ≤ k) {w : ℝ} (hw : 0 < w) :
    ∃ A : ℝ, ∀ z : Fin k → ℝ, 2 * ‖z‖ - A ≤ thetaE z w := by
  have hη := slopeSum_pos hk
  have ha := tilt_pos hk
  have hσ : 0 < √w := sqrt_pos.2 hw
  set c := tilt k + 2 * slopeSum k with hc
  have h1 : ∀ s : ℝ, 2 * slopeSum k * |s| - √w * (1 + c ^ 2 / 2) ≤ pot s w - tilt k * s := fun s => by
    have h2 := mul_le_mul_of_nonneg_left (neg_one_add_le_m (|s| / √w)) hσ.le
    have h3 : √w * m (|s| / √w) = pot s w := pot_abs s w
    have h4 : 0 ≤ √w * ((|s| / √w - c) ^ 2 / 2) := by positivity
    have h5 : √w * (|s| / √w) = |s| := by field_simp
    have h6 : √w * ((|s| / √w - c) ^ 2 / 2)
        = √w * ((|s| / √w) ^ 2 / 2) - c * (√w * (|s| / √w)) + √w * (c ^ 2 / 2) := by ring
    have h7 := mul_le_mul_of_nonneg_left (le_abs_self s) ha.le
    rw [h6, h5, hc] at h4
    rw [h3] at h2
    rw [← hc] at h4
    have h8 : c * |s| = tilt k * |s| + 2 * slopeSum k * |s| := by rw [hc]; ring
    linarith
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨k * (√w * (1 + c ^ 2 / 2)) / slopeSum k, fun z => ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖z i‖)
  have h2 : ‖z‖ ≤ |z i| := (pi_norm_le_iff_of_nonempty z).2 fun j => by
    rw [← Real.norm_eq_abs, hi]
    exact le_ciSup (f := fun i => ‖z i‖) (Set.finite_range _).bddAbove j
  have h3 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin k))) => h1 (z j)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h3
  have h4 : |z i| ≤ ∑ j, |z j| := single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) (by linarith : 0 ≤ 2 * slopeSum k)
  rw [thetaE, le_div_iff₀ hη, sub_mul, div_mul_cancel₀ _ hη.ne']
  linarith

/-- The largest coordinate. -/
noncomputable def top (v : Fin k → ℝ) : ℝ := ⨆ i, v i

theorem le_top (v : Fin k → ℝ) (i : Fin k) : v i ≤ top v := le_ciSup (Set.finite_range v).bddAbove i

theorem top_le [NeZero k] {v : Fin k → ℝ} {a : ℝ} (h : ∀ i, v i ≤ a) : top v ≤ a := ciSup_le h

theorem continuous_top [NeZero k] : Continuous (top : (Fin k → ℝ) → ℝ) := by
  refine (LipschitzWith.of_le_add fun v v' => ?_ : LipschitzWith 1 (top : (Fin k → ℝ) → ℝ)).continuous
  refine top_le fun i => ?_
  have h1 := le_top v' i
  have h2 := dist_le_pi_dist v v' i
  rw [Real.dist_eq] at h2
  linarith [le_abs_self (v i - v' i)]

/-- A minimizer of `Θ(z, w) + max_i (z_i - S_i)`. -/
theorem exists_minimizerE [NeZero k] (hk : 2 ≤ k) (S : Fin k → ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ z : Fin k → ℝ, ∀ z' : Fin k → ℝ, thetaE z w + top (z - S) ≤ thetaE z' w + top (z' - S) := by
  obtain ⟨A, hA⟩ := exists_le_thetaE hk hw
  refine Continuous.exists_forall_le (f := fun z : Fin k → ℝ => thetaE z w + top (z - S))
    ((continuous_thetaE w).add (continuous_top.comp (continuous_id.sub continuous_const))) ?_
  refine tendsto_atTop_mono (f := fun z : Fin k → ℝ => ‖z‖ + -(A + ‖S‖)) (fun z => ?_)
    (tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop (E := Fin k → ℝ)))
  have h1 := hA z
  have h2 := le_top (z - S) 0
  have h3 := norm_le_pi_norm z 0
  have h4 := norm_le_pi_norm S 0
  rw [Real.norm_eq_abs] at h3 h4
  rw [Pi.sub_apply] at h2
  linarith [neg_abs_le (z 0), le_abs_self (S 0)]

theorem hasDerivAt_thetaE (z g : Fin k → ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun t : ℝ => thetaE (z + t • g) w) (-∑ i, playE z w i * g i) 0 := by
  have hσ : √w ≠ 0 := (sqrt_pos.2 hw).ne'
  have h1 : ∀ i ∈ (univ : Finset (Fin k)),
      HasDerivAt (fun t : ℝ => pot ((z + t • g) i) w - tilt k * (z + t • g) i)
        (expInt (z i / √w) * g i - tilt k * g i) 0 := by
    intro i _
    have h0 : HasDerivAt (fun t : ℝ => z i + t * g i) (g i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g i)).const_add (z i)
    have h3 := ((hasDerivAt_m ((z i + 0 * g i) / √w)).comp (0 : ℝ) (h0.div_const √w)).const_mul √w
    refine (h3.sub (h0.const_mul (tilt k))).congr_deriv ?_
    rw [zero_mul, add_zero]
    field_simp
  refine ((HasDerivAt.fun_sum h1).div_const (slopeSum k)).congr_deriv ?_
  rw [sum_div, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [playE]; ring

section Min

variable [NeZero k] {S z : Fin k → ℝ} {w : ℝ} (hw : 0 < w)
  (hz : ∀ z' : Fin k → ℝ, thetaE z w + top (z - S) ≤ thetaE z' w + top (z' - S))
include hw hz

theorem sum_play_le_top (g : Fin k → ℝ) : ∑ i, playE z w i * g i ≤ top g := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_thetaE z g hw)
  have h2 : Tendsto (fun t : ℝ => t⁻¹ • (thetaE (z + (0 + t) • g) w - thetaE (z + (0 : ℝ) • g) w))
      (𝓝[>] 0) (𝓝 (-∑ i, playE z w i * g i)) :=
    h1.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  refine neg_le_neg_iff.1 (ge_of_tendsto h2 ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have h3 := hz (z + t • g)
  have h4 : top (z + t • g - S) ≤ top (z - S) + t * top g := top_le fun i => by
    have e1 := le_top (z - S) i
    have e2 := mul_le_mul_of_nonneg_left (le_top g i) ht.le
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
    linarith
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht]
  linarith

theorem playE_mem : playE z w ∈ stdSimplex ℝ (Fin k) := by
  refine ⟨fun i => ?_, le_antisymm ?_ ?_⟩
  · have h1 := sum_play_le_top hw hz (Pi.single i (-1))
    have h2 : top (Pi.single i (-1) : Fin k → ℝ) ≤ 0 := top_le fun j => by
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [h]
    simp only [Pi.single_apply, mul_ite, mul_neg, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h1
    linarith
  · have h1 := sum_play_le_top hw hz fun _ => 1
    have h2 : top (fun _ => 1 : Fin k → ℝ) ≤ 1 := top_le fun _ => le_rfl
    simp only [mul_one] at h1
    exact h1.trans h2
  · have h1 := sum_play_le_top hw hz fun _ => -1
    have h2 : top (fun _ => -1 : Fin k → ℝ) ≤ -1 := top_le fun _ => le_rfl
    simp only [mul_neg, mul_one, sum_neg_distrib] at h1
    linarith

theorem abs_minimizerE_le (hk : 2 ≤ k) (i : Fin k) : |z i| ≤ expertBeta k * √w := by
  have hσ : 0 < √w := sqrt_pos.2 hw
  have hη := slopeSum_pos hk
  have hb := (expertBeta_mem hk).1
  have hp := playE_mem hw hz
  have h1 : 0 ≤ playE z w i := hp.1 i
  have h2 : playE z w i ≤ 1 := by
    rw [← hp.2]
    exact single_le_sum (f := playE z w) (fun j _ => hp.1 j) (mem_univ i)
  rw [playE, div_le_one hη, slopeSum] at h2
  rw [playE, le_div_iff₀ hη, zero_mul] at h1
  have h3 : z i / √w ≤ expertBeta k := by
    have h4 : z i / √w ≤ expertBeta k / (k - 1) := strictMono_expInt.le_iff_le.1 (by
      have : tilt k = expInt (expertBeta k / (k - 1)) := rfl
      linarith)
    exact h4.trans (div_le_self hb.le (one_le_sub_one hk))
  have h4 : -expertBeta k ≤ z i / √w := strictMono_expInt.le_iff_le.1 (by rw [expInt_neg]; linarith)
  rw [abs_le, ← neg_mul]
  exact ⟨(le_div_iff₀ hσ).1 h4, (div_le_iff₀ hσ).1 h3⟩

end Min

theorem expertConst_eq : expertConst k = k * coordConst (expertBeta k) / slopeSum k := by
  rw [expertConst, coordConst, slopeSum, tilt]
  ring

/-- **One step**, for losses in `[-1, 1]` and a clock that moves by `1`. -/
theorem thetaE_step (hk : 2 ≤ k) {z g : Fin k → ℝ} {w : ℝ} (hw : 1 ≤ w) (hz : ∀ i, |z i| ≤ expertBeta k * √w)
    (hg : ∀ i, |g i| ≤ 1) :
    thetaE (z + g) (w + 1) ≤ thetaE z w - ∑ i, playE z w i * g i + expertConst k * log ((w + 1) / w) := by
  have hη := slopeSum_pos hk
  have h1 : ∑ i, (pot ((z + g) i) (w + 1) - tilt k * (z + g) i)
      ≤ ∑ i, (pot (z i) w - tilt k * z i - slopeSum k * (playE z w i * g i)
        + coordConst (expertBeta k) * log ((w + 1) / w)) :=
    sum_le_sum fun i _ => by
      have h2 := pot_le_step (expertBeta_mem hk).1.le hw (hz i) (hg i) le_rfl
      rw [one_pow] at h2
      have h3 : slopeSum k * (playE z w i * g i) = tilt k * g i - expInt (z i / √w) * g i := by
        rw [playE]; field_simp
      rw [h3, Pi.add_apply]
      linarith
  have h4 : ∑ i, (pot (z i) w - tilt k * z i - slopeSum k * (playE z w i * g i)
        + coordConst (expertBeta k) * log ((w + 1) / w))
      = ∑ i, (pot (z i) w - tilt k * z i) - slopeSum k * ∑ i, playE z w i * g i
        + k * (coordConst (expertBeta k) * log ((w + 1) / w)) := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [h4] at h1
  have h2 := div_le_div_of_nonneg_right h1 hη.le
  rw [expertConst_eq]
  refine h2.trans (le_of_eq ?_)
  rw [add_div, sub_div, mul_div_cancel_left₀ _ hη.ne', thetaE]
  ring

/-! ## The learner -/

theorem experts_upper_beta {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : Learner (Fin k → ℝ) (Fin k → ℝ),
      (∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) ∧
      ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤
          (expertBeta k * √(1 + T) + expertConst k * log (1 + T)
            - k / (expInt (expertBeta k) + expInt (expertBeta k / (k - 1)))) / 2 := by
  have : NeZero k := ⟨by omega⟩
  have hmin : ∀ (S : Fin k → ℝ) (t : ℕ), ∃ z : Fin k → ℝ, ∀ z' : Fin k → ℝ,
      thetaE z (1 + t) + top (z - S) ≤ thetaE z' (1 + t) + top (z' - S) := fun S t =>
    exists_minimizerE hk S (by positivity)
  choose z hz using hmin
  refine ⟨fun t past => playE (z (∑ j, fun i => 2 * past j i - 1) t) (1 + t),
    fun t past => playE_mem (by positivity) (hz _ t), fun ℓ hℓ T => ?_⟩
  set g : ℕ → Fin k → ℝ := fun t i => 2 * ℓ t i - 1 with hg
  set S : ℕ → Fin k → ℝ := fun t => ∑ s ∈ range t, g s with hS
  set q : ℕ → Fin k → ℝ := fun t => playE (z (S t) t) (1 + t) with hq
  have hq1 : ∀ t, ∑ i, q t i = 1 := fun t => (playE_mem (by positivity) (hz (S t) t)).2
  have hg1 : ∀ t i, |g t i| ≤ 1 := fun t i => by
    have := hℓ t i
    simp only [hg]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set F : ℕ → ℝ := fun t => thetaE (z (S t) t) (1 + t) + top (z (S t) t - S t) with hF
  have hstep : ∀ t, F (t + 1) ≤ F t - ∑ i, q t i * g t i + expertConst k * (log (1 + (t + 1 : ℕ)) - log (1 + t)) := by
    intro t
    have h1 := hz (S (t + 1)) (t + 1) (z (S t) t + g t)
    have h2 := thetaE_step hk (z := z (S t) t) (g := g t) (w := 1 + t) (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      (abs_minimizerE_le (by positivity) (hz (S t) t) hk) (hg1 t)
    rw [log_div (by positivity) (by positivity)] at h2
    have e : z (S t) t + g t - S (t + 1) = z (S t) t - S t := by
      simp only [hS, sum_range_succ]; abel
    have e2 : (1 : ℝ) + ((t + 1 : ℕ) : ℝ) = 1 + t + 1 := by push_cast; ring
    rw [e, e2] at h1
    simp only [hF]
    rw [e2]
    linarith
  have hsum : ∀ T : ℕ, ∑ t ∈ range T, ∑ i, q t i * g t i + F T ≤ F 0 + expertConst k * log (1 + T) := by
    intro T
    induction T with
    | zero => simp
    | succ t ih =>
      have := hstep t
      rw [sum_range_succ]
      linarith
  have h0 : F 0 ≤ -(k / slopeSum k) := by
    have h1 := hz (S 0) 0 0
    have e1 : S 0 = 0 := by simp [hS]
    have e3 : thetaE (0 : Fin k → ℝ) (1 + (0 : ℕ)) = -(k / slopeSum k) := by
      simp [thetaE, pot, neg_div]
    refine h1.trans ?_
    rw [e3]
    exact add_le_of_nonpos_right (top_le fun i => by simp [e1])
  -- the best expert
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => ∑ t ∈ range T, ℓ t i)
  have hT : -S T i - expertBeta k * √(1 + T) ≤ F T := by
    have h1 := neg_sub_le_thetaE hk (z (S T) T) (by positivity : (0 : ℝ) < 1 + T) i
    have h2 := le_top (z (S T) T - S T) i
    rw [Pi.sub_apply] at h2
    simp only [hF]
    linarith
  have hST : S T i = 2 * ∑ t ∈ range T, ℓ t i - T := by
    simp only [hS, hg, Finset.sum_apply, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hpay : ∀ t, ∑ i, q t i * g t i = 2 * ∑ i, q t i * ℓ t i - 1 := fun t => by
    rw [← hq1 t, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [hg]; ring
  have hreg : expertRegret (fun t past => playE (z (∑ j, fun i => 2 * past j i - 1) t) (1 + t)) ℓ T
      = ∑ t ∈ range T, ∑ i, q t i * ℓ t i - ∑ t ∈ range T, ℓ t i := by
    rw [expertRegret, ← hi]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [hq, hS, hg]
    rw [Fin.sum_univ_eq_sum_range (fun s => fun i => 2 * ℓ s i - 1) t]
  have h4 := hsum T
  simp only [hpay, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at h4
  have e1 : expInt (expertBeta k) + expInt (expertBeta k / (k - 1)) = slopeSum k := rfl
  rw [hreg, e1]
  rw [hST] at hT
  linarith

/-- `experts_upper_beta` without its negative term. -/
theorem experts_upper {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : Learner (Fin k → ℝ) (Fin k → ℝ),
      (∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) ∧
      ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤ expertBeta k / 2 * √(1 + T) + expertConst k / 2 * log (1 + T) := by
  obtain ⟨p, hp, h⟩ := experts_upper_beta hk
  refine ⟨p, hp, fun ℓ hℓ T => (h ℓ hℓ T).trans ?_⟩
  have h1 : 0 ≤ (k : ℝ) / (expInt (expertBeta k) + expInt (expertBeta k / (k - 1))) :=
    div_nonneg (Nat.cast_nonneg k) (slopeSum_pos hk).le
  linarith

end UnknownHorizon
