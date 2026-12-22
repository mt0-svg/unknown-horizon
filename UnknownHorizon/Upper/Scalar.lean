/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.OneVar

@[expose] public section

/-!
# The one step inequality on real numbers and its sum

`r` and `r'` are the norms of the sum of the losses before and after a
step of norm `a`; `J` is the linear term, `E` an error. No normed space appears here.
-/

open Real Finset

namespace UnknownHorizon

/-- The algebra of `scalar_step_space`, with `L = h'(y) / y`, `K = k(y)`, `δ = |y' - y|³`. -/
theorem scalar_core {y y' a D σ J E L K G H H' δ : ℝ} (hσ : 0 < σ) (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hL0 : 0 ≤ L) (hLK : L ≤ K) (hG : 0 ≤ G) (hq : (y' - y) ^ 2 ≤ a ^ 2 / σ ^ 2)
    (hc : δ ≤ a ^ 3 / σ ^ 3) (h2 : σ ^ 2 * (y' ^ 2 - y ^ 2) - (D * a ^ 2 + E) ≤ 2 * J)
    (ht : H' ≤ H + L * y * (y' - y) + K * (y' - y) ^ 2 / 2 + G * δ / 6) :
    σ * H' ≤ σ * H + L * (J / σ) + K * (D * a ^ 2 + E) / (2 * σ) + G * a ^ 3 / (6 * σ ^ 2) := by
  have h4 : L * (σ * (y' ^ 2 - y ^ 2)) - L * (D * a ^ 2 + E) / σ ≤ 2 * (L * (J / σ)) := by
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hL0) hσ.le
    have e1 : L * (σ ^ 2 * (y' ^ 2 - y ^ 2) - (D * a ^ 2 + E)) / σ
        = L * (σ * (y' ^ 2 - y ^ 2)) - L * (D * a ^ 2 + E) / σ := by field_simp
    have e2 : L * (2 * J) / σ = 2 * (L * (J / σ)) := by ring
    linarith
  have h5 : σ * ((K - L) * (y' - y) ^ 2) ≤ (K - L) * (D * a ^ 2) / σ := by
    have e0 : (y' - y) ^ 2 ≤ D * a ^ 2 / σ ^ 2 := by
      refine hq.trans ?_
      gcongr
      nlinarith [sq_nonneg a]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e0 (sub_nonneg.2 hLK)) hσ.le
    have e1 : σ * ((K - L) * (D * a ^ 2 / σ ^ 2)) = (K - L) * (D * a ^ 2) / σ := by field_simp
    linarith
  have h6 : σ * (G * δ) ≤ G * a ^ 3 / σ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hG) hσ.le
    have e1 : σ * (G * (a ^ 3 / σ ^ 3)) = G * a ^ 3 / σ ^ 2 := by field_simp
    linarith
  have h7 : L * E / σ ≤ K * E / σ := by gcongr
  have ht' := mul_le_mul_of_nonneg_left ht hσ.le
  have g1 : K * (D * a ^ 2 + E) / (2 * σ)
      = ((K - L) * (D * a ^ 2) / σ + L * (D * a ^ 2 + E) / σ + (K * E / σ - L * E / σ)) / 2 := by
    field_simp
    ring
  have g2 : G * a ^ 3 / (6 * σ ^ 2) = G * a ^ 3 / σ ^ 2 / 6 := by field_simp
  have g3 : σ * (H + L * y * (y' - y) + K * (y' - y) ^ 2 / 2 + G * δ / 6)
      = σ * H + L * (σ * (y' ^ 2 - y ^ 2)) / 2 + σ * ((K - L) * (y' - y) ^ 2) / 2
        + σ * (G * δ) / 6 := by ring
  rw [g1, g2]
  linarith

/-- The step at a fixed clock `σ²`. -/
theorem scalar_step_space {r r' a D σ J E : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (ha : |r' - r| ≤ a)
    (hD : 1 ≤ D) (hσ : 0 < σ) (hE : 0 ≤ E) (hJ : |J| ≤ r * a)
    (h2 : r' ^ 2 ≤ r ^ 2 + 2 * J + D * a ^ 2 + E) :
    σ * h (r' / σ) ≤ σ * h (r / σ) + slope (r / σ) * (J / r)
      + k (r / σ) * (D * a ^ 2 + E) / (2 * σ) + gamma ^ 2 * a ^ 3 / (6 * σ ^ 2) := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  set y := r / σ with hy
  set y' := r' / σ with hy'
  have hy0 : 0 ≤ y := div_nonneg hr hσ.le
  have hy'0 : 0 ≤ y' := div_nonneg hr' hσ.le
  have er : r = σ * y := by rw [hy]; field_simp
  have er' : r' = σ * y' := by rw [hy']; field_simp
  -- `L = h'(y) / y`
  obtain ⟨L, hL0, hLk, hLy, hLJ⟩ : ∃ L : ℝ, 0 ≤ L ∧ L ≤ k y ∧ slope y = L * y ∧
      slope y * (J / r) = L * (J / σ) := by
    rcases hr.eq_or_lt with h0 | h0
    · have hy00 : y = 0 := by rw [hy, ← h0, zero_div]
      have hJ0 : J = 0 := by
        rw [← h0, zero_mul] at hJ
        exact abs_nonpos_iff.1 hJ
      exact ⟨0, le_rfl, (k_pos y).le, by rw [hy00]; simp, by rw [hJ0]; simp⟩
    · have hy1 : 0 < y := div_pos h0 hσ
      refine ⟨slope y / y, div_nonneg (slope_nonneg hy0) hy0, ?_, by field_simp, ?_⟩
      · rw [div_le_iff₀ hy1, mul_comm]
        exact slope_le_mul_k hy0
      · rw [hy]; field_simp
  have ht := h_le_taylor hy0 hy'0
  have hd : |y' - y| ≤ a / σ := by
    rw [hy, hy', ← sub_div, abs_div, abs_of_pos hσ]
    gcongr
  have hd0 : 0 ≤ |y' - y| := abs_nonneg _
  have hq : (y' - y) ^ 2 ≤ a ^ 2 / σ ^ 2 := by
    rw [← sq_abs, ← div_pow]
    gcongr
  have hc : |y' - y| ^ 3 ≤ a ^ 3 / σ ^ 3 := by
    rw [← div_pow]
    gcongr
  have h3 : σ ^ 2 * (y' ^ 2 - y ^ 2) - (D * a ^ 2 + E) ≤ 2 * J := by
    have e1 : σ ^ 2 * (y' ^ 2 - y ^ 2) = r' ^ 2 - r ^ 2 := by rw [er, er']; ring
    linarith
  rw [hLy] at ht
  rw [hLJ]
  exact scalar_core hσ hD hE hL0 hLk (sq_nonneg _) hq hc h3 ht

/-- The change of clock, from the convexity of `h` alone. -/
theorem scalar_step_time {r σ σ' : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ σ') :
    σ' * h (r / σ') ≤ σ * h (r / σ) - k (r / σ') * (σ' - σ) := by
  have h0 : 0 < σ' := hσ.trans_le hσ'
  have h1 := mul_le_mul_of_nonneg_left (h_tangent (r / σ') (r / σ)) hσ.le
  have h2 := h_sub_mul_slope (y := r / σ')
  have h3 : σ * (slope (r / σ') * (r / σ - r / σ')) = (σ' - σ) * (r / σ' * slope (r / σ')) := by
    field_simp
  have h4 : k (r / σ') = r / σ' * slope (r / σ') - h (r / σ') := by linarith
  rw [h4]
  nlinarith

/-- **One step**: the change of the potential in one round, for real numbers. -/
theorem scalar_step {r r' a D W J E : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (ha : |r' - r| ≤ a)
    (hD : 1 ≤ D) (hW : 0 < W) (hE : 0 ≤ E) (hJ : |J| ≤ r * a)
    (h2 : r' ^ 2 ≤ r ^ 2 + 2 * J + D * a ^ 2 + E) :
    √(D * (W + a ^ 2)) * h (r' / √(D * (W + a ^ 2))) ≤
      √(D * W) * h (r / √(D * W)) + slope (r / √(D * W)) * (J / r)
        + gamma ^ 2 * a ^ 3 / (6 * (W + a ^ 2)) + gamma ^ 2 / 2 * a * log ((W + a ^ 2) / W)
        + gamma * E / (2 * √(D * (W + a ^ 2))) := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  have hD0 : 0 < D := by linarith
  have hW' : 0 < W + a ^ 2 := by positivity
  set σ := √(D * W) with hσd
  set σ' := √(D * (W + a ^ 2)) with hσd'
  have hσ : 0 < σ := sqrt_pos.2 (by positivity)
  have hσ' : 0 < σ' := sqrt_pos.2 (by positivity)
  have hσσ : σ ≤ σ' := sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have s1 : σ ^ 2 = D * W := sq_sqrt (by positivity)
  have s2 : σ' ^ 2 = D * (W + a ^ 2) := sq_sqrt (by positivity)
  have hA := scalar_step_space hr hr' ha hD hσ' hE hJ h2
  have hB := scalar_step_time (r := r) hσ hσσ
  have hy'0 : 0 ≤ r / σ' := div_nonneg hr hσ'.le
  have hk := k_pos (r / σ')
  have hkg := k_le_gamma hy'0
  -- the terms in `k`
  have h3 : k (r / σ') * (D * a ^ 2 + E) / (2 * σ') - k (r / σ') * (σ' - σ)
      ≤ gamma * E / (2 * σ') := by
    have e1 : D * a ^ 2 = σ' ^ 2 - σ ^ 2 := by rw [s1, s2]; ring
    have e2 : k (r / σ') * (D * a ^ 2 + E) / (2 * σ') - k (r / σ') * (σ' - σ)
        = k (r / σ') * E / (2 * σ') - k (r / σ') * (σ' - σ) ^ 2 / (2 * σ') := by
      rw [e1]; field_simp; ring
    have e3 : 0 ≤ k (r / σ') * (σ' - σ) ^ 2 / (2 * σ') := by positivity
    have e4 : k (r / σ') * E / (2 * σ') ≤ gamma * E / (2 * σ') := by gcongr
    linarith
  -- the cubic term
  have h4 : gamma ^ 2 * a ^ 3 / (6 * σ' ^ 2) ≤ gamma ^ 2 * a ^ 3 / (6 * (W + a ^ 2)) := by
    rw [s2]
    gcongr
    nlinarith
  -- the change of slope
  have h5 : (slope (r / σ') - slope (r / σ)) * (J / r)
      ≤ gamma ^ 2 / 2 * a * log ((W + a ^ 2) / W) := by
    have hlog0 : 0 ≤ log ((W + a ^ 2) / W) :=
      log_nonneg ((one_le_div hW).2 (by nlinarith [sq_nonneg a]))
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [div_zero, mul_zero]
      positivity
    · have g1 := slope_sub_le_log (div_pos h0 hσ') (div_le_div_of_nonneg_left hr hσ hσσ)
      have g2 : r / σ / (r / σ') = σ' / σ := by field_simp
      have g3 : log (σ' / σ) = log ((W + a ^ 2) / W) / 2 := by
        have : (σ' / σ) ^ 2 = (W + a ^ 2) / W := by
          rw [div_pow, s1, s2]; field_simp
        rw [← this, log_pow]
        push_cast
        ring
      rw [g2, g3] at g1
      have g4 : 0 ≤ slope (r / σ) - slope (r / σ') :=
        sub_nonneg.2 (monotone_slope (div_le_div_of_nonneg_left hr hσ hσσ))
      have g5 : -a ≤ J / r := by
        rw [le_div_iff₀ h0]
        linarith [(abs_le.1 hJ).1]
      nlinarith [mul_le_mul_of_nonneg_left g5 g4]
  have h6 : (slope (r / σ') - slope (r / σ)) * (J / r)
      = slope (r / σ') * (J / r) - slope (r / σ) * (J / r) := by ring
  linarith

/-- **The sum over the rounds**: `r t`, `a t` are the norms of the sum of the first `t` losses and of
the loss of round `t`, `-slope(·) J t / r t` is what the learner pays at round `t`. -/
theorem scalar_regret {D : ℝ} (hD : 1 ≤ D) {r a J E : ℕ → ℝ} (h0 : r 0 = 0) (hr : ∀ t, 0 ≤ r t)
    (ha : ∀ t, |r (t + 1) - r t| ≤ a t) (ha1 : ∀ t, a t ≤ 1) (hE : ∀ t, 0 ≤ E t)
    (hJ : ∀ t, |J t| ≤ r t * a t)
    (h2 : ∀ t, r (t + 1) ^ 2 ≤ r t ^ 2 + 2 * J t + D * a t ^ 2 + E t) (T : ℕ) :
    ∑ t ∈ range T, -(slope (r t / √(D * (1 + ∑ s ∈ range t, a s ^ 2))) * (J t / r t)) + r T ≤
      gamma * √(D * (1 + ∑ s ∈ range T, a s ^ 2))
        + 2 * gamma ^ 2 / 3 * log (1 + ∑ s ∈ range T, a s ^ 2) - c * √D
        + ∑ t ∈ range T, gamma * E t / 2 := by
  set W : ℕ → ℝ := fun t => 1 + ∑ s ∈ range t, a s ^ 2 with hW
  have hWs : ∀ t, W (t + 1) = W t + a t ^ 2 := fun t => by
    simp only [hW, sum_range_succ]; ring
  have hW1 : ∀ t, 1 ≤ W t := fun t => by
    have : 0 ≤ ∑ s ∈ range t, a s ^ 2 := sum_nonneg fun s _ => sq_nonneg _
    simp only [hW]; linarith
  have main : ∀ T : ℕ, ∑ t ∈ range T, -(slope (r t / √(D * W t)) * (J t / r t))
      + √(D * W T) * h (r T / √(D * W T)) ≤
        2 * gamma ^ 2 / 3 * log (W T) - c * √D + ∑ t ∈ range T, gamma * E t / 2 := by
    intro T
    induction T with
    | zero =>
      have : W 0 = 1 := by simp [hW]
      rw [this, h0]
      simp [h_zero, mul_comm]
    | succ t ih =>
      have ht := scalar_step (hr t) (hr (t + 1)) (ha t) hD
        (by linarith [hW1 t] : 0 < W t) (hE t) (hJ t) (h2 t)
      rw [← hWs t] at ht
      have hw0 : 0 < W t := by linarith [hW1 t]
      have hw0' : 0 < W (t + 1) := by linarith [hW1 (t + 1)]
      have ha0 : 0 ≤ a t := (abs_nonneg _).trans (ha t)
      have hlog : a t ^ 2 / W (t + 1) ≤ log (W (t + 1) / W t) := by
        have := one_sub_inv_le_log_of_pos (div_pos hw0' hw0)
        rw [inv_div] at this
        have e : 1 - W t / W (t + 1) = a t ^ 2 / W (t + 1) := by
          rw [eq_div_iff hw0'.ne', sub_mul, div_mul_cancel₀ _ hw0'.ne', hWs t]; ring
        linarith
      have hlog0 : 0 ≤ log (W (t + 1) / W t) := le_trans (by positivity) hlog
      have e1 : gamma ^ 2 * a t ^ 3 / (6 * W (t + 1)) ≤ gamma ^ 2 / 6 * log (W (t + 1) / W t) := by
        have : a t ^ 3 / W (t + 1) ≤ a t ^ 2 / W (t + 1) := by
          gcongr ?_ / _
          nlinarith [sq_nonneg (a t), ha1 t]
        have := mul_le_mul_of_nonneg_left (this.trans hlog)
          (by positivity : (0 : ℝ) ≤ gamma ^ 2 / 6)
        calc gamma ^ 2 * a t ^ 3 / (6 * W (t + 1))
            = gamma ^ 2 / 6 * (a t ^ 3 / W (t + 1)) := by field_simp
          _ ≤ _ := this
      have e2 : gamma ^ 2 / 2 * a t * log (W (t + 1) / W t)
          ≤ gamma ^ 2 / 2 * log (W (t + 1) / W t) := by
        have : gamma ^ 2 / 2 * a t ≤ gamma ^ 2 / 2 := by nlinarith [ha1 t, sq_nonneg gamma]
        gcongr
      have e3 : gamma * E t / (2 * √(D * W (t + 1))) ≤ gamma * E t / 2 := by
        have h1 : 1 ≤ √(D * W (t + 1)) := one_le_sqrt.2 (by nlinarith [hW1 (t + 1)])
        have h3 : 0 ≤ gamma * E t := mul_nonneg gamma_pos.le (hE t)
        gcongr
        linarith
      rw [log_div hw0'.ne' hw0.ne'] at e1 e2
      rw [log_div hw0'.ne' hw0.ne'] at ht
      rw [sum_range_succ, sum_range_succ]
      linarith
  have h1 := main T
  have hσ : 0 < √(D * W T) := sqrt_pos.2 (mul_pos (by linarith) (by linarith [hW1 T]))
  have h3 := mul_le_mul_of_nonneg_left (sub_gamma_le_h (r T / √(D * W T))) hσ.le
  have h4 : √(D * W T) * (r T / √(D * W T) - gamma) = r T - gamma * √(D * W T) := by field_simp
  linarith

end UnknownHorizon
