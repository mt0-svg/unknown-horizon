/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Gamma

@[expose] public section

/-!
# The functions `h`, `slope` and `k`

On `[0, ∞)`: `h` is convex with derivative `slope ∈ [0, 1]`, `h(y) - y slope(y) = -k(y)`, and `h` is
below its second order expansion with coefficient `k` and an error `γ² |z - y|³ / 6`
(`h_le_taylor`).
-/

open Real Set

namespace UnknownHorizon

theorem c_pos : 0 < c := mul_pos gamma_pos (exp_pos _)

theorem c_mul_exp : c * exp (gamma ^ 2 / 2) = gamma := by
  rw [c, mul_assoc, ← exp_add, neg_div, neg_add_cancel, exp_zero, mul_one]

theorem c_mul_expInt : c * expInt gamma = 1 := by
  have h1 : gamma * (c * expInt gamma) = gamma * 1 := by
    rw [mul_left_comm, gamma_mul_expInt, c_mul_exp, mul_one]
  exact mul_left_cancel₀ gamma_pos.ne' h1

/-- `k(y) = min (c exp(y²/2), γ)` for `y ≥ 0`. -/
noncomputable def k (y : ℝ) : ℝ := c * exp (min y gamma ^ 2 / 2)

theorem k_pos (y : ℝ) : 0 < k y := mul_pos c_pos (exp_pos _)

theorem slope_eq (y : ℝ) : slope y = c * expInt (min y gamma) := by
  rw [slope]
  split_ifs with hy
  · rw [min_eq_left hy]
  · rw [min_eq_right (not_le.1 hy).le, c_mul_expInt]

@[simp] theorem slope_zero : slope 0 = 0 := by simp [slope, gamma_pos.le]

theorem h_zero : h 0 = -c := by simp [h, gamma_pos.le]

theorem monotone_slope : Monotone slope := fun x y hxy => by
  rw [slope_eq, slope_eq]
  exact mul_le_mul_of_nonneg_left (strictMono_expInt.monotone (min_le_min_right _ hxy)) c_pos.le

theorem slope_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ slope y := by
  simpa using monotone_slope hy

theorem slope_le_one (y : ℝ) : slope y ≤ 1 := by
  rw [slope_eq, ← c_mul_expInt]
  exact mul_le_mul_of_nonneg_left (strictMono_expInt.monotone (min_le_right _ _)) c_pos.le

theorem k_le_gamma {y : ℝ} (hy : 0 ≤ y) : k y ≤ gamma := by
  rw [k, ← c_mul_exp]
  have h0 : 0 ≤ min y gamma := le_min hy gamma_pos.le
  have h1 : min y gamma ≤ gamma := min_le_right _ _
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) c_pos.le
  rw [c_mul_exp]
  gcongr

theorem hasDerivAt_h (y : ℝ) : HasDerivAt h (slope y) y := by
  have hl : ∀ x, HasDerivAt (fun x => c * m x) (c * expInt x) x := fun x =>
    (hasDerivAt_m x).const_mul c
  have hr : ∀ x : ℝ, HasDerivAt (fun x => x - gamma) 1 x := fun x =>
    (hasDerivAt_id x).sub_const gamma
  have el : ∀ x, x ≤ gamma → h x = c * m x := fun x hx => by rw [h, ite_eq_left hx, m]
  have er : ∀ x, gamma ≤ x → h x = x - gamma := fun x hx => by
    rcases hx.eq_or_lt with rfl | hx
    · rw [el _ le_rfl, m_gamma, mul_zero, sub_self]
    · rw [h, ite_eq_right (not_le.2 hx)]
  rcases lt_trichotomy y gamma with hy | hy | hy
  · rw [slope, ite_eq_left hy.le]
    refine (hl y).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with x hx using el x (le_of_lt hx)
  · subst hy
    have h1 : HasDerivWithinAt h (slope gamma) (Iic gamma) gamma := by
      rw [slope, ite_eq_left le_rfl]
      exact (hl gamma).hasDerivWithinAt.congr (fun x hx => el x hx) (el _ le_rfl)
    have h2 : HasDerivWithinAt h (slope gamma) (Ici gamma) gamma := by
      rw [slope, ite_eq_left le_rfl, c_mul_expInt]
      exact (hr gamma).hasDerivWithinAt.congr (fun x hx => er x hx) (er _ le_rfl)
    have h3 := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3
  · rw [slope, ite_eq_right (not_le.2 hy)]
    refine (hr y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with x hx using er x (le_of_lt hx)

/-- `h(y) - y h'(y) = -k(y)`. -/
theorem h_sub_mul_slope {y : ℝ} : h y - y * slope y = -k y := by
  rw [h, slope, k]
  split_ifs with hy
  · rw [min_eq_left hy]; ring
  · rw [min_eq_right (not_le.1 hy).le, c_mul_exp]; ring

/-- `h` is convex: it is above its tangent lines. -/
theorem h_tangent (y z : ℝ) : h y + slope y * (z - y) ≤ h z :=
  tangent_le hasDerivAt_h monotone_slope y z

theorem sub_gamma_le_h (y : ℝ) : y - gamma ≤ h y := by
  rcases le_total y gamma with hy | hy
  · have h1 := h_tangent gamma y
    have h2 : h gamma = 0 := by
      rw [h, ite_eq_left le_rfl, ← m, m_gamma, mul_zero]
    have h3 : slope gamma = 1 := by rw [slope, ite_eq_left le_rfl, c_mul_expInt]
    rw [h2, h3] at h1
    linarith
  · rcases hy.eq_or_lt with rfl | hy
    · rw [h, ite_eq_left le_rfl, ← m, m_gamma]; simp
    · rw [h, ite_eq_right (not_le.2 hy)]

/-- `h'(y) ≤ y k(y)`. -/
theorem slope_le_mul_k {y : ℝ} (hy : 0 ≤ y) : slope y ≤ y * k y := by
  have h0 : 0 ≤ min y gamma := le_min hy gamma_pos.le
  have h1 := mul_le_mul_of_nonneg_left (expInt_le h0) c_pos.le
  have h2 := mul_le_mul_of_nonneg_right (min_le_left y gamma) (k_pos y).le
  rw [slope_eq]
  rw [k] at h2 ⊢
  linarith

/-- Going down, `h'` decreases at most at the rate `k`, on clamped points. -/
theorem slope_sub_le {y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) :
    slope y - slope z ≤ k y * (min y gamma - min z gamma) := by
  have h0 : 0 ≤ min z gamma := le_min hz gamma_pos.le
  have h1 : min z gamma ≤ min y gamma := min_le_min_right _ hzy
  have h2 : expInt (min y gamma) ≤ expInt (min z gamma)
      + exp (min y gamma ^ 2 / 2) * (min y gamma - min z gamma) := by
    refine le_of_hasDerivAt_le
      (g := fun u => expInt (min z gamma) + exp (min y gamma ^ 2 / 2) * (u - min z gamma))
      (g' := fun _ => exp (min y gamma ^ 2 / 2)) h1 hasDerivAt_expInt (fun u => ?_) (by simp)
      fun u hu1 hu2 => exp_le_exp.2 (by nlinarith)
    have := (((hasDerivAt_id u).sub_const (min z gamma)).const_mul
      (exp (min y gamma ^ 2 / 2))).const_add (expInt (min z gamma))
    simpa using this
  rw [slope_eq, slope_eq, k]
  nlinarith [mul_le_mul_of_nonneg_left h2 c_pos.le]

/-- Going up, `h'` increases at most at the rate `k`, with an error of the second order. -/
theorem slope_le_add {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    slope z ≤ slope y + k y * (z - y) + gamma ^ 2 * (z - y) ^ 2 / 2 := by
  set u := min y gamma with hu
  set v := min z gamma with hv
  have h0 : 0 ≤ u := le_min hy gamma_pos.le
  have h1 : u ≤ v := min_le_min_right _ hyz
  have h2 : v ≤ gamma := min_le_right _ _
  have h3 : v - u ≤ z - y := by
    rcases le_total z gamma with hz | hz
    · rw [hu, hv, min_eq_left hz, min_eq_left (hyz.trans hz)]
    · rcases le_total y gamma with hy' | hy'
      · rw [hu, hv, min_eq_right hz, min_eq_left hy']; linarith
      · rw [hu, hv, min_eq_right hz, min_eq_right hy']; linarith
  have h4 : c * expInt v ≤ c * expInt u + k y * (v - u) + gamma ^ 2 * (v - u) ^ 2 / 2 := by
    refine le_of_hasDerivAt_le (f := fun x => c * expInt x) (f' := fun x => c * exp (x ^ 2 / 2))
      (g := fun x => c * expInt u + k y * (x - u) + gamma ^ 2 * (x - u) ^ 2 / 2)
      (g' := fun x => k y + gamma ^ 2 * (x - u)) h1 (fun x => (hasDerivAt_expInt x).const_mul c)
      (fun x => ?_) (by simp) fun x hx1 hx2 => ?_
    · have hd := (hasDerivAt_id x).sub_const u
      have := ((hd.const_mul (k y)).const_add (c * expInt u)).add
        (((hd.pow 2).const_mul (gamma ^ 2)).div_const 2)
      refine this.congr_deriv ?_
      simp
      ring
    · -- `exp(x²/2) - exp(u²/2) ≤ exp(x²/2) (x² - u²)/2 ≤ x exp(x²/2) (x - u)`
      have hx0 : 0 ≤ x := h0.trans hx1.le
      have e1 : exp (x ^ 2 / 2) * (1 + (u ^ 2 / 2 - x ^ 2 / 2)) ≤ exp (u ^ 2 / 2) := by
        have := add_one_le_exp (u ^ 2 / 2 - x ^ 2 / 2)
        have h5 := mul_le_mul_of_nonneg_left this (exp_pos (x ^ 2 / 2)).le
        rw [← exp_add] at h5
        ring_nf at h5 ⊢
        exact h5
      have e2 : c * exp (x ^ 2 / 2) ≤ gamma := by
        rw [← c_mul_exp]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) c_pos.le
        have : x ≤ gamma := hx2.le.trans h2
        gcongr
      have e3 := mul_le_mul_of_nonneg_left e1 c_pos.le
      have e4 : 0 < c * exp (x ^ 2 / 2) := mul_pos c_pos (exp_pos _)
      have e5 : (c * exp (x ^ 2 / 2)) * ((x ^ 2 - u ^ 2) / 2)
          ≤ gamma * (gamma * (x - u)) := by
        have : x ≤ gamma := hx2.le.trans h2
        refine mul_le_mul e2 ?_ (by nlinarith) gamma_pos.le
        nlinarith
      have e6 : k y = c * exp (u ^ 2 / 2) := rfl
      rw [e6]
      nlinarith
  have h5 : 0 ≤ v - u := by linarith
  have h6 := mul_le_mul_of_nonneg_left h3 (k_pos y).le
  have h7 : gamma ^ 2 * (v - u) ^ 2 ≤ gamma ^ 2 * (z - y) ^ 2 := by gcongr
  rw [slope_eq, slope_eq]
  linarith

/-- `h` is below its second order expansion with coefficient `k`, up to a cubic error, on both
sides. -/
theorem h_le_taylor {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    h z ≤ h y + slope y * (z - y) + k y * (z - y) ^ 2 / 2 + gamma ^ 2 * |z - y| ^ 3 / 6 := by
  rcases le_total y z with hyz | hyz
  · rw [abs_of_nonneg (sub_nonneg.2 hyz)]
    refine le_of_hasDerivAt_le
      (g := fun x => h y + slope y * (x - y) + k y * (x - y) ^ 2 / 2 + gamma ^ 2 * (x - y) ^ 3 / 6)
      (g' := fun x => slope y + k y * (x - y) + gamma ^ 2 * (x - y) ^ 2 / 2) hyz hasDerivAt_h
      (fun x => ?_) (by simp) fun x hx _ => slope_le_add hy hx.le
    have hd := (hasDerivAt_id x).sub_const y
    have := (((hd.const_mul (slope y)).const_add (h y)).add
      (((hd.pow 2).const_mul (k y)).div_const 2)).add
      (((hd.pow 3).const_mul (gamma ^ 2)).div_const 6)
    refine this.congr_deriv ?_
    simp
    ring
  · have h1 : h y + slope y * (y - y) + k y * (y - y) ^ 2 / 2 - h y
        ≤ h y + slope y * (z - y) + k y * (z - y) ^ 2 / 2 - h z := by
      have hd : ∀ x : ℝ, HasDerivAt
          (fun x => -(h y + slope y * (x - y) + k y * (x - y) ^ 2 / 2 - h x))
          (-(slope y + k y * (x - y) - slope x)) x := fun x => by
        have hd := (hasDerivAt_id x).sub_const y
        have := ((((hd.const_mul (slope y)).const_add (h y)).add
          (((hd.pow 2).const_mul (k y)).div_const 2)).sub (hasDerivAt_h x)).neg
        refine this.congr_deriv ?_
        simp
        ring
      have := le_of_hasDerivAt_le hyz (fun x => hasDerivAt_const x
        (-(h y + slope y * (z - y) + k y * (z - y) ^ 2 / 2 - h z))) hd le_rfl fun x hx1 hx2 => by
          have h2 := slope_sub_le (hz.trans hx1.le) hx2.le
          have h3 : min y gamma - min x gamma ≤ y - x := by
            rcases le_total x gamma with hx | hx
            · rw [min_eq_left hx]; linarith [min_le_left y gamma]
            · rw [min_eq_right hx, min_eq_right (hx.trans hx2.le)]; linarith
          have h4 := mul_le_mul_of_nonneg_left h3 (k_pos y).le
          linarith
      linarith
    have h2 : 0 ≤ gamma ^ 2 * |z - y| ^ 3 / 6 := by positivity
    simp only [sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h1
    linarith

/-- The change of `h'` along `y`: at most `γ²` times the change of `log`. -/
theorem slope_sub_le_log {y z : ℝ} (hz : 0 < z) (hzy : z ≤ y) :
    slope y - slope z ≤ gamma ^ 2 * log (y / z) := by
  have hy : 0 < y := hz.trans_le hzy
  have h1 := slope_sub_le hz.le hzy
  set u := min z gamma with hu
  set v := min y gamma with hv
  have hu0 : 0 < u := lt_min hz gamma_pos
  have hv0 : 0 < v := lt_min hy gamma_pos
  have huv : u ≤ v := min_le_min_right _ hzy
  have h2 : k y * (v - u) ≤ gamma * (v - u) :=
    mul_le_mul_of_nonneg_right (k_le_gamma hy.le) (by linarith)
  -- `v - u ≤ v log(v / u)`
  have h3 : v - u ≤ v * log (v / u) := by
    have h4 := one_sub_inv_le_log_of_pos (div_pos hv0 hu0)
    rw [inv_div] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 hv0.le
    have h6 : v * (1 - u / v) = v - u := by field_simp
    linarith
  have h4 : log (v / u) ≤ log (y / z) := by
    refine log_le_log (div_pos hv0 hu0) ?_
    rw [div_le_div_iff₀ hu0 hz]
    rcases le_total z gamma with hz' | hz'
    · rw [hu, min_eq_left hz']
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hz.le
    · rw [hu, hv, min_eq_right hz', min_eq_right (hz'.trans hzy)]
      nlinarith [gamma_pos]
  have h5 : 0 ≤ log (v / u) := log_nonneg ((one_le_div hu0).2 huv)
  have h6 : v * log (v / u) ≤ gamma * log (y / z) :=
    mul_le_mul (min_le_right _ _) h4 h5 gamma_pos.le
  have h7 := mul_le_mul_of_nonneg_left (h3.trans h6) gamma_pos.le
  nlinarith

end UnknownHorizon
