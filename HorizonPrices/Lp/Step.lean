/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Martingale
public import HorizonPrices.Lp.Psi
public import HorizonPrices.Lp.Strip
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# `ω(q - 1)` bounds the trees

The proof of `smooth_q_upper`, through the trees. Let the norm satisfy
`((‖S + g‖^q + ‖S - g‖^q) / 2)^(2/q) ≤ ‖S‖² + D ‖g‖²` with `D = q - 1 ≥ 1`. The potential `√W φ(‖S‖/√W)` does not
increase in the mean over a step: up to `o(e²)` for a small step (`small_step`), then for a step of any size (`any_step`),
because the potential is convex in the clock.
-/

open Real Set Filter Topology UnknownHorizon

namespace HorizonPrices

/-! ## Two tools -/

/-- A second-order expansion. -/
theorem taylor2 {f f' : ℝ → ℝ} {f₂ x : ℝ} (h : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (h' : HasDerivAt f' f₂ x) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ δ in 𝓝 (0 : ℝ), |f (x + δ) - (f x + f' x * δ + f₂ / 2 * δ ^ 2)| ≤ η * δ ^ 2 := by
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), HasDerivAt f (f' (x + δ)) (x + δ) := by
    have : Tendsto (fun δ : ℝ => x + δ) (𝓝 0) (𝓝 x) := by
      have : Continuous fun δ : ℝ => x + δ := by fun_prop
      exact this.tendsto' 0 x (add_zero x)
    exact this.eventually h
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ‖f' (x + δ) - f' x - δ • f₂‖ ≤ η * ‖δ‖ :=
    (hasDerivAt_iff_isLittleO_nhds_zero.1 h').def hη
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with δ hδ
  have hsub : ∀ z ∈ Metric.closedBall (0 : ℝ) |δ|, z ∈ Metric.ball (0 : ℝ) ρ := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hδ ⊢
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz.trans_lt hδ
  have h4 : ∀ z ∈ Metric.closedBall (0 : ℝ) |δ|,
      HasDerivWithinAt (fun δ => f (x + δ) - (f x + f' x * δ + f₂ / 2 * δ ^ 2)) (f' (x + z) - f' x - z * f₂)
        (Metric.closedBall 0 |δ|) z := fun z hz => by
    have d1 : HasDerivAt (fun δ => f (x + δ)) (f' (x + z)) z := (h3 z (hsub z hz)).1.comp_const_add x z
    have d2 : HasDerivAt (fun δ : ℝ => f x + f' x * δ + f₂ / 2 * δ ^ 2) (f' x + z * f₂) z := by
      refine ((((hasDerivAt_id z).const_mul (f' x)).const_add (f x)).fun_add
        ((hasDerivAt_pow 2 z).const_mul (f₂ / 2))).congr_deriv ?_
      simp
      ring
    refine ((d1.fun_sub d2).congr_deriv ?_).hasDerivWithinAt
    ring
  have h5 := (convex_closedBall (0 : ℝ) |δ|).norm_image_sub_le_of_norm_hasDerivWithin_le h4
    (C := η * |δ|) (fun z hz => by
      have h6 := (h3 z (hsub z hz)).2
      rw [smul_eq_mul] at h6
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
      rwa [Metric.mem_closedBall, dist_zero_right] at hz)
    (Metric.mem_closedBall_self (abs_nonneg δ))
    (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] : δ ∈ Metric.closedBall (0 : ℝ) |δ|)
  have e : f (x + 0) - (f x + f' x * 0 + f₂ / 2 * 0 ^ 2) = 0 := by simp
  simp only [e, sub_zero, Real.norm_eq_abs] at h5
  rwa [mul_assoc, ← sq, sq_abs] at h5

/-- A function with a derivative that does not decrease is above its tangents. -/
theorem tangent_le_on {f f' : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x + f' x * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hin : ∀ z ∈ Icc x y, z ∈ s := fun z hz => hs.out hx hy hz
    obtain ⟨z, hz, h1⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun z hz => (hf z (hin z hz)).continuousAt.continuousWithinAt) fun z hz => hf z (hin z (Ioo_subset_Icc_self hz))
    have h2 := hmono hx (hin z (Ioo_subset_Icc_self hz)) hz.1.le
    rw [h1, le_div_iff₀ (by linarith)] at h2
    linarith
  · simp
  · have hin : ∀ z ∈ Icc y x, z ∈ s := fun z hz => hs.out hy hx hz
    obtain ⟨z, hz, h1⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun z hz => (hf z (hin z hz)).continuousAt.continuousWithinAt) fun z hz => hf z (hin z (Ioo_subset_Icc_self hz))
    have h2 := hmono (hin z (Ioo_subset_Icc_self hz)) hx hz.2.le
    rw [h1, div_le_iff₀ (by linarith)] at h2
    linarith

/-! ## The potential with its clock -/

variable {D : ℝ}

/-- `√w φ(r/√w)`. -/
noncomputable def gphi (D r w : ℝ) : ℝ := √w * phi D (r / √w)

/-- Its derivative in the clock. -/
noncomputable def dclock (D r w : ℝ) : ℝ := -(kap D (r / √w) / (2 * √w))

theorem hasDerivAt_gphi_clock (hD : 1 ≤ D) {r w : ℝ} (hr : 0 ≤ r) (hw : 0 < w) :
    HasDerivAt (fun w => gphi D r w) (dclock D r w) w := by
  have hσ := sqrt_pos.2 hw
  have h1 : HasDerivAt (fun w => √w) (1 / (2 * √w)) w := hasDerivAt_sqrt hw.ne'
  have h2 : HasDerivAt (fun w => r / √w) (-(r * (1 / (2 * √w))) / √w ^ 2) w := by
    refine ((hasDerivAt_const w r).fun_div h1 hσ.ne').congr_deriv ?_
    ring
  have h3 := (hasDerivAt_phi hD (by linarith [div_nonneg hr hσ.le] : -1 / 2 ≤ r / √w)).comp w h2
  refine (h1.fun_mul h3).congr_deriv ?_
  simp only [Function.comp, dclock, kap]
  field_simp
  ring

theorem dclock_mono (hD : 1 ≤ D) {r : ℝ} (hr : 0 ≤ r) : MonotoneOn (dclock D r) (Ioi 0) := fun w hw w' hw' h => by
  have h1 : 0 < √w := sqrt_pos.2 hw
  have h2 : 0 < √w' := sqrt_pos.2 hw'
  have h3 : √w ≤ √w' := sqrt_le_sqrt h
  have h4 : kap D (r / √w') ≤ kap D (r / √w) :=
    kap_mono hD (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) (div_le_div_of_nonneg_left hr h1 h3)
  have h5 := (kap_pos hD (by positivity : 0 ≤ r / √w)).le
  refine neg_le_neg (div_le_div₀ h5 h4 (by positivity) (by linarith))

/-- The potential is above its tangents in the clock. -/
theorem clock_tangent (hD : 1 ≤ D) {r w w' : ℝ} (hr : 0 ≤ r) (hw : 0 < w) (hw' : 0 < w') :
    gphi D r w + dclock D r w * (w' - w) ≤ gphi D r w' :=
  tangent_le_on ordConnected_Ioi (fun _ hx => hasDerivAt_gphi_clock hD hr hx) (dclock_mono hD hr) hw hw'

theorem dclock_neg (hD : 1 ≤ D) {r w : ℝ} (hr : 0 ≤ r) (hw : 0 < w) : dclock D r w < 0 := by
  have h1 : 0 < √w := sqrt_pos.2 hw
  have h2 := kap_pos hD (by positivity : 0 ≤ r / √w)
  exact neg_neg_of_pos (by positivity)

/-! ## Small steps -/

/-- What the hypothesis on the norm says of a small step, to the second order. -/
theorem norm_expand {q r a : ℝ} (hq : 2 ≤ q) (hr : 0 < r) (ha : 0 < a) {P Q : ℝ → ℝ}
    (hP : ∀ e, 0 < e → |P e - r| ≤ a * e) (hQ : ∀ e, 0 < e → |Q e - r| ≤ a * e)
    (hP0 : ∀ e, 0 ≤ P e) (hQ0 : ∀ e, 0 ≤ Q e)
    (hS : ∀ e, 0 < e → ((P e ^ q + Q e ^ q) / 2) ^ (2 / q) ≤ r ^ 2 + (q - 1) * (a * e) ^ 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), r * ((P e - r) + (Q e - r)) + (q - 1) * (((P e - r) ^ 2 + (Q e - r) ^ 2) / 2)
      ≤ (q - 1) * (a * e) ^ 2 + η * (a * e) ^ 2 := by
  have hq0 : 0 < q := by linarith
  set c := r ^ (q - 2) with hc
  have hc0 : 0 < c := rpow_pos_of_pos hr _
  have e1 : r ^ (q - 1) = c * r := by
    rw [hc, ← rpow_add_one hr.ne']
    congr 1
    ring
  have e2 : r ^ q = c * r ^ 2 := by
    rw [hc, ← rpow_two, ← rpow_add hr]
    congr 1
    ring
  set η' := η * q * c / (2 * q) with hη'
  have hη'0 : 0 < η' := by positivity
  -- the power, near `r`
  have T1 : ∀ᶠ δ in 𝓝 (0 : ℝ), |(r + δ) ^ q - (r ^ q + q * r ^ (q - 1) * δ + q * (q - 1) * r ^ (q - 2) / 2 * δ ^ 2)|
      ≤ η' * δ ^ 2 := by
    refine taylor2 (f := fun t => t ^ q) (f' := fun t => q * t ^ (q - 1)) (f₂ := q * (q - 1) * r ^ (q - 2)) ?_ ?_ hη'0
    · filter_upwards [lt_mem_nhds hr] with t ht
      exact hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    · refine ((hasDerivAt_rpow_const (x := r) (p := q - 1) (Or.inl hr.ne')).const_mul q).congr_deriv ?_
      rw [show q - 1 - 1 = q - 2 by ring]
      ring
  -- the right side
  have T2 : ∀ᶠ s in 𝓝 (0 : ℝ), |(r ^ 2 + s) ^ (q / 2) - (r ^ q + q / 2 * c * s)| ≤ η' * |s| := by
    have d : HasDerivAt (fun s : ℝ => (r ^ 2 + s) ^ (q / 2)) (q / 2 * c) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => r ^ 2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      refine (h1.rpow_const (p := q / 2) (Or.inl (by simp [hr.ne']))).congr_deriv ?_
      rw [add_zero, ← rpow_two, ← rpow_mul hr.le, show (2 : ℝ) * (q / 2 - 1) = q - 2 by ring, one_mul]
    have h2 := (hasDerivAt_iff_isLittleO_nhds_zero.1 d).def hη'0
    filter_upwards [h2] with s hs
    have e3 : (r ^ 2 + 0) ^ (q / 2) = r ^ q := by
      rw [add_zero, ← rpow_two, ← rpow_mul hr.le]
      congr 1
      ring
    rw [zero_add, e3, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hs
    rw [← sub_sub, mul_comm (q / 2 * c)]
    exact hs
  have hae : Tendsto (fun e : ℝ => a * e) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun e : ℝ => a * e := by fun_prop
    exact (this.tendsto' 0 0 (mul_zero a)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ {R : ℝ → ℝ}, (∀ e, 0 < e → |R e - r| ≤ a * e) → Tendsto (fun e => R e - r) (𝓝[>] 0) (𝓝 0) :=
    fun {R} hR => squeeze_zero_norm' (by
      filter_upwards [self_mem_nhdsWithin] with e he
      exact hR e he) hae
  have hs : Tendsto (fun e : ℝ => (q - 1) * (a * e) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (hae.pow 2).const_mul (q - 1)
    simpa using this
  filter_upwards [(hsmall hP).eventually T1, (hsmall hQ).eventually T1, hs.eventually T2, self_mem_nhdsWithin]
    with e h1 h2 h3 (he : 0 < e)
  rw [add_sub_cancel, e1, e2, ← hc] at h1 h2
  rw [e2] at h3
  have hD : 0 ≤ q - 1 := by linarith
  have hsq : ∀ {x : ℝ}, |x| ≤ a * e → x ^ 2 ≤ (a * e) ^ 2 := fun {x} hx => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have b1 := hsq (hP e he)
  have b2 := hsq (hQ e he)
  have h4 : (P e ^ q + Q e ^ q) / 2 ≤ (r ^ 2 + (q - 1) * (a * e) ^ 2) ^ (q / 2) := by
    have h5 := rpow_le_rpow (by have := hP0 e; have := hQ0 e; positivity) (hS e he) (by positivity : 0 ≤ q / 2)
    rwa [← rpow_mul (by have := hP0 e; have := hQ0 e; positivity), show 2 / q * (q / 2) = 1 by field_simp,
      rpow_one] at h5
  have h5 := (abs_le.1 h1).1
  have h6 := (abs_le.1 h2).1
  have h7 := (abs_le.1 h3).2
  rw [abs_of_nonneg (by positivity : 0 ≤ (q - 1) * (a * e) ^ 2)] at h7
  -- divide by `q c / 2`
  have hk : 0 < q * c / 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h8 : η' * ((P e - r) ^ 2 / 2 + (Q e - r) ^ 2 / 2 + (q - 1) * (a * e) ^ 2) ≤ η' * (q * (a * e) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hη'0.le
  have h9 : η' * (q * (a * e) ^ 2) = q * c / 2 * (η * (a * e) ^ 2) := by
    rw [hη']
    field_simp
  linarith

/-- **Small steps.** -/
theorem small_step {q r w a : ℝ} (hq : 2 ≤ q) (hr : 0 ≤ r) (hw : 0 < w) (ha : 0 < a) {P Q : ℝ → ℝ}
    (hP : ∀ e, 0 < e → |P e - r| ≤ a * e) (hQ : ∀ e, 0 < e → |Q e - r| ≤ a * e)
    (hP0 : ∀ e, 0 ≤ P e) (hQ0 : ∀ e, 0 ≤ Q e)
    (hS : ∀ e, 0 < e → ((P e ^ q + Q e ^ q) / 2) ^ (2 / q) ≤ r ^ 2 + (q - 1) * (a * e) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), (gphi (q - 1) (P e) (w + (a * e) ^ 2) + gphi (q - 1) (Q e) (w + (a * e) ^ 2)) / 2
      ≤ gphi (q - 1) r w + ε * (a * e) ^ 2 := by
  set D := q - 1 with hDdef
  have hD : 1 ≤ D := by linarith
  set σ := √w with hσ
  have hσ0 : 0 < σ := sqrt_pos.2 hw
  have hσ2 : σ ^ 2 = w := sq_sqrt hw.le
  set y := r / σ with hy
  have hy0 : 0 ≤ y := by positivity
  have hyr : y * σ = r := div_mul_cancel₀ _ hσ0.ne'
  set κ := kap D y with hκ
  have hae : Tendsto (fun e : ℝ => a * e) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun e : ℝ => a * e := by fun_prop
    exact (this.tendsto' 0 0 (mul_zero a)).mono_left nhdsWithin_le_nhds
  have hlim : ∀ {R : ℝ → ℝ}, (∀ e, 0 < e → |R e - r| ≤ a * e) → Tendsto (fun e => R e - r) (𝓝[>] 0) (𝓝 0) :=
    fun {R} hR => squeeze_zero_norm' (by
      filter_upwards [self_mem_nhdsWithin] with e he
      exact hR e he) hae
  -- in the norm, at the clock `w`
  have T1 : ∀ᶠ δ in 𝓝 (0 : ℝ), |phi D (y + δ) - (phi D y + dphi D y * δ + ddphi D y / 2 * δ ^ 2)|
      ≤ ε * σ / 4 * δ ^ 2 := by
    refine taylor2 ?_ (hasDerivAt_dphi hD (by linarith)) (by positivity)
    filter_upwards [lt_mem_nhds (by linarith : -1 / 2 < y)] with z hz
    exact hasDerivAt_phi hD (le_of_lt hz)
  have hT : ∀ {R : ℝ → ℝ}, (∀ e, 0 < e → |R e - r| ≤ a * e) → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      σ * phi D (R e / σ) ≤ σ * phi D y + dphi D y * (R e - r) + ddphi D y / (2 * σ) * (R e - r) ^ 2
        + ε / 4 * (a * e) ^ 2 := fun {R} hR => by
    have h1 : Tendsto (fun e => (R e - r) / σ) (𝓝[>] 0) (𝓝 0) := by
      have := (hlim hR).div_const σ
      rwa [zero_div] at this
    filter_upwards [h1.eventually T1, self_mem_nhdsWithin] with e h2 (he : 0 < e)
    have e1 : y + (R e - r) / σ = R e / σ := by rw [hy]; ring
    rw [e1] at h2
    have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 hσ0.le
    have h4 : (R e - r) ^ 2 ≤ (a * e) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR e he) 2
    have h5 : σ * (ε * σ / 4 * ((R e - r) / σ) ^ 2) = ε / 4 * (R e - r) ^ 2 := by field_simp
    have h6 : σ * (phi D y + dphi D y * ((R e - r) / σ) + ddphi D y / 2 * ((R e - r) / σ) ^ 2)
        = σ * phi D y + dphi D y * (R e - r) + ddphi D y / (2 * σ) * (R e - r) ^ 2 := by field_simp
    rw [h5, mul_sub, h6] at h3
    linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ε / 4)]
  -- in the clock
  have hC : ∀ {R : ℝ → ℝ}, (∀ e, 0 < e → |R e - r| ≤ a * e) → (∀ e, 0 ≤ R e) → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      gphi D (R e) (w + (a * e) ^ 2) ≤ σ * phi D (R e / σ) - (κ / (2 * σ) - ε / 4) * (a * e) ^ 2 :=
    fun {R} hR hR0 => by
    have h1 : Tendsto R (𝓝[>] 0) (𝓝 r) := by
      have := (hlim hR).add_const r
      simpa using this
    have h2 : Tendsto (fun e : ℝ => √(w + (a * e) ^ 2)) (𝓝[>] 0) (𝓝 σ) := by
      have h3 := (hae.pow 2).const_add w
      rw [zero_pow two_ne_zero, add_zero] at h3
      exact (continuous_sqrt.tendsto w).comp h3
    have h4 : Tendsto (fun e => dclock D (R e) (w + (a * e) ^ 2)) (𝓝[>] 0) (𝓝 (-(κ / (2 * σ)))) := by
      have h5 : ContinuousAt (kap D) y := (hasDerivAt_kap hD (by linarith)).continuousAt
      exact ((h5.tendsto.comp (h1.div h2 hσ0.ne')).div (h2.const_mul 2) (by positivity)).neg
    filter_upwards [h4.eventually (gt_mem_nhds (by linarith : -(κ / (2 * σ)) < -(κ / (2 * σ)) + ε / 4)),
      self_mem_nhdsWithin] with e h5 (he : 0 < e)
    have h6 := clock_tangent hD (hR0 e) (by positivity : 0 < w + (a * e) ^ 2) hw
    have h7 : gphi D (R e) w = σ * phi D (R e / σ) := rfl
    have h8 := mul_le_mul_of_nonneg_right (le_of_lt h5) (sq_nonneg (a * e))
    have h9 : w - (w + (a * e) ^ 2) = -(a * e) ^ 2 := by ring
    rw [h7, h9] at h6
    linarith
  -- the two orders together
  have hN : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      dphi D y * (((P e - r) + (Q e - r)) / 2) + ddphi D y / (2 * σ) * (((P e - r) ^ 2 + (Q e - r) ^ 2) / 2)
        ≤ κ / (2 * σ) * (a * e) ^ 2 + ε / 4 * (a * e) ^ 2 := by
    have hsq : ∀ {R : ℝ → ℝ}, (∀ e, 0 < e → |R e - r| ≤ a * e) → ∀ e, 0 < e → (R e - r) ^ 2 ≤ (a * e) ^ 2 :=
      fun {R} hR e he => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hR e he) 2
    have h1 : ddphi D y / (2 * σ) ≤ κ / (2 * σ) :=
      div_le_div_of_nonneg_right (ddphi_le_kap hD hy0) (by positivity)
    have h2 : 0 ≤ ddphi D y / (2 * σ) := div_nonneg (ddphi_nonneg hD y) (by positivity)
    rcases hr.eq_or_lt with h0 | h0
    · -- at `0` the first order vanishes
      have h3 : dphi D y = 0 := by rw [hy, ← h0, zero_div, dphi_zero]
      filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
      have h4 := hsq hP e he
      have h5 := hsq hQ e he
      have h6 := mul_le_mul h1 (by linarith : ((P e - r) ^ 2 + (Q e - r) ^ 2) / 2 ≤ (a * e) ^ 2) (by positivity)
        (h2.trans h1)
      rw [h3, zero_mul, zero_add]
      have : 0 ≤ ε / 4 * (a * e) ^ 2 := by positivity
      linarith
    · have hd0 := dphi_nonneg hD hy0
      set k := dphi D y / (2 * r) with hk
      have hk0 : 0 ≤ k := by positivity
      have hkκ : D * k ≤ κ / (2 * σ) := by
        have h3 := dphi_le_kap hD hy0
        rw [hk, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * σ)
        refine h4.trans (le_of_eq ?_)
        rw [← hyr, ← hκ]
        ring
      filter_upwards [norm_expand hq h0 ha hP hQ hP0 hQ0 hS (by positivity : 0 < ε / (4 * (k + 1))),
        self_mem_nhdsWithin] with e h3 (he : 0 < e)
      have h4 := hsq hP e he
      have h5 := hsq hQ e he
      set M := ((P e - r) ^ 2 + (Q e - r) ^ 2) / 2 with hM
      have h6 := mul_le_mul_of_nonneg_left h3 hk0
      have h7 : dphi D y * (((P e - r) + (Q e - r)) / 2) = k * (r * ((P e - r) + (Q e - r))) := by
        rw [hk]; field_simp
      have h8 : k * (ε / (4 * (k + 1)) * (a * e) ^ 2) ≤ ε / 4 * (a * e) ^ 2 := by
        have h9 : k * (ε / (4 * (k + 1))) ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 0 ≤ ε := hε.le
          linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
      have h9 := mul_le_mul_of_nonneg_right hkκ (by linarith : 0 ≤ (a * e) ^ 2 - M)
      have h10 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ M)
      rw [h7]
      linarith
  filter_upwards [hT hP, hT hQ, hC hP hP0, hC hQ hQ0, hN] with e h1 h2 h3 h4 h5
  have h6 : gphi D r w = σ * phi D y := rfl
  rw [h6]
  have h7 : 0 ≤ ε * (a * e) ^ 2 := by positivity
  linarith

/-! ## A step of any size -/

section Space

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem continuousOn_gphi (hD : 1 ≤ D) : ContinuousOn (fun z : ℝ × ℝ => gphi D z.1 z.2) (Ici 0 ×ˢ Ioi 0) := by
  rintro ⟨r, w⟩ ⟨hr, hw⟩
  have hr : 0 ≤ r := hr
  have hw : 0 < w := hw
  have h1 : 0 < √w := sqrt_pos.2 hw
  have h2 : ContinuousAt (fun z : ℝ × ℝ => √z.2) (r, w) := (continuous_sqrt.comp continuous_snd).continuousAt
  have h3 : ContinuousAt (phi D) (r / √w) :=
    (hasDerivAt_phi hD (by linarith [div_nonneg hr h1.le])).continuousAt
  have h4 : ContinuousAt (fun z : ℝ × ℝ => z.1 / √z.2) (r, w) := continuousAt_fst.div h2 h1.ne'
  exact (h2.mul (ContinuousAt.comp (f := fun z : ℝ × ℝ => z.1 / √z.2) h3 h4)).continuousWithinAt

/-- **A step of any size** does not increase the mean of the potential. -/
theorem any_step {q : ℝ} (hq : 2 ≤ q)
    (hS : ∀ S g : Y, ((‖S + g‖ ^ q + ‖S - g‖ ^ q) / 2) ^ (2 / q) ≤ ‖S‖ ^ 2 + (q - 1) * ‖g‖ ^ 2) (S y : Y) {W : ℝ}
    (hW : 0 < W) :
    (gphi (q - 1) ‖S + y‖ (W + ‖y‖ ^ 2) + gphi (q - 1) ‖S - y‖ (W + ‖y‖ ^ 2)) / 2 ≤ gphi (q - 1) ‖S‖ W := by
  have hD : 1 ≤ q - 1 := by linarith
  rcases (norm_nonneg y).eq_or_lt with h0 | ha
  · have : y = 0 := norm_eq_zero.1 h0.symm
    subst this
    simp
  set a := ‖y‖ with hadef
  have hc : ∀ w, 0 ≤ w → 0 < W + a ^ 2 * w := fun w hw => by positivity
  have h := strip (v := fun t w => gphi (q - 1) ‖S + t • y‖ (W + a ^ 2 * w)) (A := √(q - 1) * √(W + a ^ 2))
    (sp := a ^ 2 * dclock (q - 1) ‖S + (1 : ℝ) • y‖ (W + a ^ 2 * 1))
    (sm := a ^ 2 * dclock (q - 1) ‖S + (-1 : ℝ) • y‖ (W + a ^ 2 * 1))
    (mul_neg_of_pos_of_neg (by positivity) (dclock_neg hD (norm_nonneg _) (hc 1 zero_le_one)))
    (mul_neg_of_pos_of_neg (by positivity) (dclock_neg hD (norm_nonneg _) (hc 1 zero_le_one)))
    ?_ ?_ ?_ ?_ ?_
  · simp only [one_smul, neg_smul, mul_one, mul_zero, add_zero, zero_smul, ← sub_eq_add_neg] at h
    exact h
  · refine (continuousOn_gphi hD).comp (f := fun z : ℝ × ℝ => (‖S + z.1 • y‖, W + a ^ 2 * z.2)) ?_ ?_
    · exact ((continuous_const.add (continuous_fst.smul continuous_const)).norm.prodMk
        (continuous_const.add (continuous_const.mul continuous_snd))).continuousOn
    · rintro ⟨t, w⟩ ⟨-, hw⟩
      exact ⟨norm_nonneg _, hc w hw⟩
  · intro t _ w hw
    have h1 := hc w hw
    have h2 := sqrt_pos.2 h1
    have h3 := mul_le_mul_of_nonneg_left (neg_sqrt_le_phi hD (by positivity : 0 ≤ ‖S + t • y‖ / √(W + a ^ 2 * w))) h2.le
    have h4 : √(W + a ^ 2 * w) ≤ √(W + a ^ 2) * √(1 + w) := by
      rw [← sqrt_mul (by positivity)]
      refine sqrt_le_sqrt ?_
      have : 0 ≤ W * w := by positivity
      linarith [sq_nonneg a, (by ring : (W + a ^ 2) * (1 + w) = W + a ^ 2 * w + W * w + a ^ 2)]
    have h5 := mul_le_mul_of_nonneg_left h4 (sqrt_nonneg (q - 1))
    simp only [gphi]
    linarith
  · intro w hw
    have h1 := clock_tangent hD (norm_nonneg (S + (1 : ℝ) • y)) (hc 1 zero_le_one) (hc w hw)
    refine le_trans (le_of_eq ?_) h1
    ring
  · intro w hw
    have h1 := clock_tangent hD (norm_nonneg (S + (-1 : ℝ) • y)) (hc 1 zero_le_one) (hc w hw)
    refine le_trans (le_of_eq ?_) h1
    ring
  · intro t _ w hw ε hε
    refine Eventually.frequently ?_
    have hmove : ∀ e : ℝ, S + (t + e) • y = S + t • y + e • y := fun e => by rw [add_smul, add_assoc]
    have hmove' : ∀ e : ℝ, S + (t - e) • y = S + t • y - e • y := fun e => by rw [sub_smul, add_sub_assoc]
    have hne : ∀ e : ℝ, 0 < e → ‖e • y‖ = a * e := fun e he => by
      rw [norm_smul, norm_of_nonneg he.le, mul_comm]
    have h1 := small_step hq (norm_nonneg (S + t • y)) (hc w hw) ha
      (P := fun e => ‖S + (t + e) • y‖) (Q := fun e => ‖S + (t - e) • y‖)
      (fun e he => by
        have h2 := abs_norm_sub_norm_le (S + (t + e) • y) (S + t • y)
        rw [hmove, add_sub_cancel_left, hne e he, ← hmove] at h2
        exact h2)
      (fun e he => by
        have h2 := abs_norm_sub_norm_le (S + (t - e) • y) (S + t • y)
        rw [hmove', sub_sub_cancel_left, norm_neg, hne e he, ← hmove'] at h2
        exact h2)
      (fun e => norm_nonneg _) (fun e => norm_nonneg _)
      (fun e he => by
        have h2 := hS (S + t • y) (e • y)
        rw [hne e he, ← hmove, ← hmove'] at h2
        exact h2) (by positivity : 0 < ε / (2 * a ^ 2))
    filter_upwards [h1, self_mem_nhdsWithin] with e h2 (he : 0 < e)
    have e1 : W + a ^ 2 * (w + e ^ 2) = W + a ^ 2 * w + (a * e) ^ 2 := by ring
    have e2 : ε / (2 * a ^ 2) * (a * e) ^ 2 = ε / 2 * e ^ 2 := by field_simp
    rw [e1]
    rw [e2] at h2
    have h3 : 0 < ε / 2 * e ^ 2 := by positivity
    linarith

theorem gphi_zero (W : ℝ) : gphi D 0 W = -(√D * √W) := by
  rw [gphi, zero_div, phi_zero]
  ring

theorem le_gphi (hD : 1 ≤ D) {r w : ℝ} (hr : 0 ≤ r) (hw : 0 < w) :
    dphi D (omega D) * (r - omega D * √w) ≤ gphi D r w := by
  have h1 : 0 < √w := sqrt_pos.2 hw
  have h2 := mul_le_mul_of_nonneg_left (tangent_le_phi hD (by positivity : 0 ≤ r / √w)) h1.le
  refine le_trans (le_of_eq ?_) h2
  field_simp

/-- **`ω(q - 1)` bounds the trees**: `E ‖Z‖ ≤ ω(q - 1) E √τ`. -/
theorem treeBound_omega {q : ℝ} (hq : 2 ≤ q)
    (hS : ∀ S g : Y, ((‖S + g‖ ^ q + ‖S - g‖ ^ q) / 2) ^ (2 / q) ≤ ‖S‖ ^ 2 + (q - 1) * ‖g‖ ^ 2) :
    TreeBound (fun S : Y => ‖S‖) (fun S => ‖S‖) (omega (q - 1)) := by
  have hD : 1 ≤ q - 1 := by linarith
  have hω := omega_pos hD
  have hsuper : ∀ (t : FairTree Y) (S : Y) (W : ℝ), 0 < W →
      t.mean (fun S => ‖S‖) (fun Z τ => gphi (q - 1) ‖Z‖ τ) S W ≤ gphi (q - 1) ‖S‖ W := by
    intro t
    induction t with
    | leaf => exact fun S W _ => le_rfl
    | node y p p' ih ih' =>
      intro S W hW
      have h1 := ih (S + y) (W + ‖y‖ ^ 2) (by positivity)
      have h2 := ih' (S - y) (W + ‖y‖ ^ 2) (by positivity)
      have h3 := any_step hq hS S y hW
      rw [FairTree.mean_node]
      linarith
  intro t
  set d := dphi (q - 1) (omega (q - 1)) with hd
  have hd0 : 0 < d := dphi_omega_pos hD
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set W := (ε / omega (q - 1)) ^ 2 with hWdef
  have hW : 0 < W := by positivity
  have hsW : √W = ε / omega (q - 1) := sqrt_sq (by positivity)
  -- the tree with the clock started at `W`
  have h1 : t.mean (fun S => ‖S‖) (fun Z τ => d * (‖Z‖ - omega (q - 1) * √τ)) 0 W ≤ 0 := by
    refine (t.mean_mono (fun Z τ hτ => le_gphi hD (norm_nonneg Z) (hW.trans_le hτ)) 0).trans
      ((hsuper t 0 W hW).trans ?_)
    rw [norm_zero, gphi_zero]
    exact neg_nonpos.2 (by positivity)
  have h2 := t.mean_shift (N := fun S : Y => ‖S‖) (fun Z τ => d * (‖Z‖ - omega (q - 1) * √τ)) 0 0 0 W
  rw [add_zero, zero_add] at h2
  rw [h2] at h1
  have h3 : t.mean (fun S => ‖S‖) (fun Z τ => d * (‖Z‖ - omega (q - 1) * √τ - ε)) (0 : Y) 0
      ≤ t.mean (fun S => ‖S‖) (fun Z τ => d * (‖Z + 0‖ - omega (q - 1) * √(τ + W))) 0 0 := by
    refine t.mean_mono (fun Z τ hτ => mul_le_mul_of_nonneg_left ?_ hd0.le) 0
    have h4 : √(τ + W) ≤ √τ + √W := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, sq_sqrt hτ, sq_sqrt hW.le]
      have := mul_nonneg (sqrt_nonneg τ) (sqrt_nonneg W)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hω.le
    rw [mul_add, hsW, mul_div_cancel₀ _ hω.ne'] at h5
    rw [add_zero]
    linarith
  have h4 := h3.trans h1
  rw [FairTree.mean_mul] at h4
  have h5 : t.mean (fun S => ‖S‖) (fun Z τ => ‖Z‖ - omega (q - 1) * √τ - ε) (0 : Y) 0 ≤ 0 := by
    by_contra h6
    exact absurd h4 (not_le.2 (mul_pos hd0 (not_le.1 h6)))
  have h6 : t.mean (fun S => ‖S‖) (fun Z τ => ‖Z‖ - omega (q - 1) * √τ - ε) (0 : Y) 0
      = t.mean (fun S => ‖S‖) (fun Z _ => ‖Z‖) 0 0
        - omega (q - 1) * t.mean (fun S => ‖S‖) (fun _ τ => √τ) 0 0 - ε := by
    have a1 := t.mean_sub_mul (N := fun S : Y => ‖S‖) (omega (q - 1)) (fun Z _ => ‖Z‖) (fun _ τ => √τ) 0 0
    have a2 := t.mean_add (N := fun S : Y => ‖S‖) (fun Z τ => ‖Z‖ - omega (q - 1) * √τ) (fun _ _ => -ε) 0 0
    rw [t.mean_const, a1] at a2
    simp only [← sub_eq_add_neg] at a2
    exact a2
  rw [h6] at h5
  linarith

end Space

end HorizonPrices
