/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Lower.Potential
public import UnknownHorizon.Sup.Lam

@[expose] public section

/-!
# One coordinate of the upper bound for `ℓ¹`

The potential `G(s, w) = √w m(s/√w)` after a step
`x` with `|x| ≤ a`, when the clock moves by `a²`.
-/

open Real

namespace UnknownHorizon

/-- `I` increases at most at the rate `exp(B²/2)` on `[-B, B]`. -/
theorem expInt_sub_le {y z B : ℝ} (hyz : y ≤ z) (hy : -B ≤ y) (hz : z ≤ B) :
    expInt z - expInt y ≤ exp (B ^ 2 / 2) * (z - y) := by
  have h := le_of_hasDerivAt_le (f := expInt)
    (g := fun u => expInt y + exp (B ^ 2 / 2) * (u - y)) (g' := fun _ => exp (B ^ 2 / 2)) hyz
    hasDerivAt_expInt (fun u => by
      have := (((hasDerivAt_id u).sub_const y).const_mul (exp (B ^ 2 / 2))).const_add (expInt y)
      simpa using this) (by simp)
    fun u hu1 hu2 => exp_le_exp.2 (by nlinarith)
  linarith

/-- `exp(u²/2)` is Lipschitz on `[-B, B]`. -/
theorem exp_sq_sub_le {u y B : ℝ} (hu : |u| ≤ B) (hy : |y| ≤ B) :
    exp (u ^ 2 / 2) - exp (y ^ 2 / 2) ≤ B * exp (B ^ 2 / 2) * |u - y| := by
  have hB : 0 ≤ B := (abs_nonneg u).trans hu
  have h1 : exp (u ^ 2 / 2) * (1 + (y ^ 2 / 2 - u ^ 2 / 2)) ≤ exp (y ^ 2 / 2) := by
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (y ^ 2 / 2 - u ^ 2 / 2))
      (exp_pos (u ^ 2 / 2)).le
    rw [← exp_add] at h2
    have e1 : u ^ 2 / 2 + (y ^ 2 / 2 - u ^ 2 / 2) = y ^ 2 / 2 := by ring
    rw [e1] at h2
    linarith
  have h3 : (u ^ 2 - y ^ 2) / 2 ≤ B * |u - y| := by
    have h4 : (u ^ 2 - y ^ 2) / 2 = (u + y) / 2 * (u - y) := by ring
    rw [h4]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le] at hu hy ⊢
    constructor <;> linarith [hu.1, hu.2, hy.1, hy.2]
  have h5 : exp (u ^ 2 / 2) ≤ exp (B ^ 2 / 2) := by
    refine exp_le_exp.2 ?_
    have := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at this
    linarith
  have h6 : exp (u ^ 2 / 2) * ((u ^ 2 - y ^ 2) / 2) ≤ exp (B ^ 2 / 2) * (B * |u - y|) :=
    (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right h5 (by positivity))
  linarith

/-- Second order expansion of `m` for an increment `d ≥ 0`. -/
theorem m_le_taylor_of_nonneg {y d B : ℝ} (hd : 0 ≤ d) (hy : |y| ≤ B) (hyd : |y + d| ≤ B) :
    m (y + d) ≤ m y + expInt y * d + exp (y ^ 2 / 2) * d ^ 2 / 2
      + B * exp (B ^ 2 / 2) * d ^ 3 / 6 := by
  set L := B * exp (B ^ 2 / 2) with hL
  have hin : ∀ t : ℝ, 0 ≤ t → t ≤ d → |y + t| ≤ B := fun t h0 h1 => by
    rw [abs_le] at hy hyd ⊢
    constructor <;> linarith [hy.1, hyd.2]
  have hs : ∀ t : ℝ, HasDerivAt (fun t => y + t) 1 t := fun t => (hasDerivAt_id t).const_add y
  have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ d →
      expInt (y + t) ≤ expInt y + exp (y ^ 2 / 2) * t + L * t ^ 2 / 2 := by
    intro t ht htd
    refine le_of_hasDerivAt_le (f := fun t => expInt (y + t)) (f' := fun t => exp ((y + t) ^ 2 / 2))
      (g := fun t => expInt y + exp (y ^ 2 / 2) * t + L * t ^ 2 / 2)
      (g' := fun t => exp (y ^ 2 / 2) + L * t) ht (fun u => ?_) (fun u => ?_) (by simp)
      fun u hu0 hu1 => ?_
    · exact ((hasDerivAt_expInt (y + u)).comp u (hs u)).congr_deriv (by ring)
    · have := (((hasDerivAt_id u).const_mul (exp (y ^ 2 / 2))).const_add (expInt y)).add
        (((hasDerivAt_pow 2 u).const_mul L).div_const 2)
      refine this.congr_deriv ?_
      norm_num
      ring
    · have h2 := exp_sq_sub_le (hin u hu0.le (hu1.le.trans htd)) hy
      rw [add_sub_cancel_left, abs_of_pos hu0] at h2
      linarith
  refine le_of_hasDerivAt_le (f := fun t => m (y + t)) (f' := fun t => expInt (y + t))
    (g := fun t => m y + expInt y * t + exp (y ^ 2 / 2) * t ^ 2 / 2 + L * t ^ 3 / 6)
    (g' := fun t => expInt y + exp (y ^ 2 / 2) * t + L * t ^ 2 / 2) hd (fun u => ?_) (fun u => ?_)
    (by simp) fun u hu0 hu1 => h1 u hu0.le hu1.le
  · exact ((hasDerivAt_m (y + u)).comp u (hs u)).congr_deriv (by ring)
  · have := ((((hasDerivAt_id u).const_mul (expInt y)).const_add (m y)).add
      (((hasDerivAt_pow 2 u).const_mul (exp (y ^ 2 / 2))).div_const 2)).add
      (((hasDerivAt_pow 3 u).const_mul L).div_const 6)
    refine this.congr_deriv ?_
    norm_num
    ring

/-- Second order expansion of `m` on `[-B, B]`. -/
theorem m_le_taylor {y d B : ℝ} (hy : |y| ≤ B) (hyd : |y + d| ≤ B) :
    m (y + d) ≤ m y + expInt y * d + exp (y ^ 2 / 2) * d ^ 2 / 2
      + B * exp (B ^ 2 / 2) * |d| ^ 3 / 6 := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]
    exact m_le_taylor_of_nonneg hd hy hyd
  · have h := m_le_taylor_of_nonneg (y := -y) (d := -d) (B := B) (by linarith) (by rwa [abs_neg])
      (by rw [← neg_add, abs_neg]; exact hyd)
    rw [← neg_add, m_neg, m_neg, expInt_neg, neg_sq, neg_sq] at h
    rw [abs_of_nonpos hd]
    linarith

/-- `log(w' / w) ≥ a² / w'` for `w' = w + a²`. -/
theorem sq_div_le_log {w a : ℝ} (hw : 0 < w) : a ^ 2 / (w + a ^ 2) ≤ log ((w + a ^ 2) / w) := by
  have hw' : 0 < w + a ^ 2 := by positivity
  have h := one_sub_inv_le_log_of_pos (div_pos hw' hw)
  rw [inv_div] at h
  have e : 1 - w / (w + a ^ 2) = a ^ 2 / (w + a ^ 2) := by field_simp; ring
  linarith

/-- The change of `I(s/√w)` with the clock. -/
theorem abs_expInt_clock_le {β s w w' : ℝ} (hβ : 0 ≤ β) (hw : 0 < w) (hww : w ≤ w')
    (hs : |s| ≤ β * √w) :
    |expInt (s / √w') - expInt (s / √w)| ≤ β * exp (β ^ 2 / 2) / 2 * log (w' / w) := by
  have hw' : 0 < w' := by linarith
  have hσ : 0 < √w := sqrt_pos.2 hw
  have hτ : 0 < √w' := sqrt_pos.2 hw'
  have hστ : √w ≤ √w' := sqrt_le_sqrt hww
  -- for `s ≥ 0`
  have pos : ∀ s : ℝ, 0 ≤ s → s ≤ β * √w →
      |expInt (s / √w') - expInt (s / √w)| ≤ β * exp (β ^ 2 / 2) / 2 * log (w' / w) := by
    intro s hs0 hs
    have h1 : s / √w' ≤ s / √w := div_le_div_of_nonneg_left hs0 hσ hστ
    have h2 : s / √w ≤ β := (div_le_iff₀ hσ).2 hs
    have h3 := expInt_sub_le h1 (by linarith [div_nonneg hs0 hτ.le]) h2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (strictMono_expInt.monotone h1))]
    refine h3.trans ?_
    have h4 : s / √w - s / √w' ≤ β * (log (w' / w) / 2) := by
      have h5 := one_sub_inv_le_log_of_pos (div_pos hτ hσ)
      have h6 : log (√w' / √w) = log (w' / w) / 2 := by
        rw [← sqrt_div hw'.le, log_sqrt (by positivity)]
      rw [inv_div, h6] at h5
      have h7 : 0 ≤ 1 - √w / √w' := sub_nonneg.2 ((div_le_one hτ).2 hστ)
      calc s / √w - s / √w' = s / √w * (1 - √w / √w') := by field_simp
        _ ≤ β * (log (w' / w) / 2) := mul_le_mul h2 h5 h7 hβ
    calc exp (β ^ 2 / 2) * (s / √w - s / √w') ≤ exp (β ^ 2 / 2) * (β * (log (w' / w) / 2)) := by
          gcongr
      _ = β * exp (β ^ 2 / 2) / 2 * log (w' / w) := by ring
  rcases le_total 0 s with h0 | h0
  · exact pos s h0 (by rwa [abs_of_nonneg h0] at hs)
  · have h := pos (-s) (by linarith) (by rwa [abs_of_nonpos h0] at hs)
    rw [neg_div, neg_div, expInt_neg, expInt_neg, ← neg_sub', abs_neg] at h
    exact h

/-- The constant of the logarithm for one coordinate. -/
noncomputable def coordConst (β : ℝ) : ℝ :=
  (β + 1) * exp ((β + 1) ^ 2 / 2) / 6 + β * exp (β ^ 2 / 2) / 2

/-- **One step for one coordinate.** -/
theorem pot_le_step {β s x a w : ℝ} (hβ : 0 ≤ β) (hw : 1 ≤ w) (hs : |s| ≤ β * √w) (hx : |x| ≤ a)
    (ha : a ≤ 1) :
    pot (s + x) (w + a ^ 2) ≤ pot s w + expInt (s / √w) * x
      + coordConst β * log ((w + a ^ 2) / w) := by
  have ha0 : 0 ≤ a := (abs_nonneg x).trans hx
  have hw0 : 0 < w := by linarith
  have hw'0 : 0 < w + a ^ 2 := by positivity
  have hww : w ≤ w + a ^ 2 := by nlinarith [sq_nonneg a]
  have hslope := abs_expInt_clock_le hβ hw0 hww hs
  have hlog := sq_div_le_log (a := a) hw0
  have hσ : 0 < √w := sqrt_pos.2 hw0
  have hτ : 0 < √(w + a ^ 2) := sqrt_pos.2 hw'0
  have hτ1 : 1 ≤ √(w + a ^ 2) := one_le_sqrt.2 (by linarith)
  have hστ : √w ≤ √(w + a ^ 2) := sqrt_le_sqrt hww
  have eσ : √w ^ 2 = w := sq_sqrt hw0.le
  have eτ : √(w + a ^ 2) ^ 2 = w + a ^ 2 := sq_sqrt hw'0.le
  set lg := log ((w + a ^ 2) / w) with hlg
  have hlg0 : 0 ≤ lg := le_trans (by positivity) hlog
  simp only [pot]
  set σ := √w with hσd
  set τ := √(w + a ^ 2) with hτd
  set y' := s / τ with hy'
  set e := exp (y' ^ 2 / 2) with he
  have he0 : 0 < e := exp_pos _
  set L := (β + 1) * exp ((β + 1) ^ 2 / 2) with hL
  have hL0 : 0 ≤ L := by positivity
  -- space
  have hy1 : |y'| ≤ β := by
    rw [hy', abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
    exact hs.trans (mul_le_mul_of_nonneg_left hστ hβ)
  have hd1 : |x / τ| ≤ 1 := by
    rw [abs_div, abs_of_pos hτ, div_le_one hτ]
    linarith
  have h1 := m_le_taylor (y := y') (d := x / τ) (B := β + 1) (by linarith)
    ((abs_add_le _ _).trans (by linarith))
  rw [← hL, ← he] at h1
  have e1 : (s + x) / τ = y' + x / τ := by rw [hy']; ring
  rw [e1]
  have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
  have e2 : τ * (m y' + expInt y' * (x / τ) + e * (x / τ) ^ 2 / 2 + L * |x / τ| ^ 3 / 6)
      = τ * m y' + expInt y' * x + e * (x ^ 2 / (2 * τ)) + L / 6 * (|x| ^ 3 / τ ^ 2) := by
    rw [abs_div, abs_of_pos hτ]
    field_simp
  rw [e2] at h2
  -- clock, from the tangent of `m` at `y'`
  have h3 : τ * m y' ≤ σ * m (s / σ) - (τ - σ) * e := by
    have h4 := mul_le_mul_of_nonneg_left
      (tangent_le hasDerivAt_m strictMono_expInt.monotone y' (s / σ)) hσ.le
    have e3 : σ * (s / σ) = τ * y' := by rw [hy']; field_simp
    have e4 : σ * (m y' + expInt y' * (s / σ - y'))
        = σ * m y' + expInt y' * (σ * (s / σ)) - σ * (expInt y' * y') := by ring
    rw [e4, e3] at h4
    have e5 : m y' = y' * expInt y' - e := rfl
    have e6 : σ * m y' + expInt y' * (τ * y') - σ * (expInt y' * y')
        = τ * m y' + (τ - σ) * e := by rw [e5]; ring
    linarith
  -- the quadratic term is paid by the clock
  have hxa : x ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rwa [sq_abs] at this
  have h5 : e * (x ^ 2 / (2 * τ)) ≤ (τ - σ) * e := by
    have h6 : x ^ 2 / (2 * τ) ≤ τ - σ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (τ - σ)]
    nlinarith
  -- the cubic term
  have h7 : L / 6 * (|x| ^ 3 / τ ^ 2) ≤ L / 6 * lg := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hlog) (by positivity)
    rw [eτ]
    refine div_le_div_of_nonneg_right ?_ hw'0.le
    have h8 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
    rw [h8, sq_abs]
    calc |x| * x ^ 2 ≤ 1 * x ^ 2 := by gcongr; linarith
      _ ≤ a ^ 2 := by linarith
  -- the change of slope
  have h9 : expInt y' * x ≤ expInt (s / σ) * x + β * exp (β ^ 2 / 2) / 2 * lg := by
    have h10 : (expInt y' - expInt (s / σ)) * x ≤ β * exp (β ^ 2 / 2) / 2 * lg * 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hslope (by linarith) (abs_nonneg _) (by positivity)
    linarith
  rw [coordConst, ← hL]
  linarith

end UnknownHorizon
