/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Lower.Game
public import UnknownHorizon.Lower.Potential

@[expose] public section

/-!
# From a bound of the value at `0` to a bound on every line

If the value at `0` is at least `- q √W - M`, then at every point `S` with `‖S‖ ≤ b √W` it is at least
`q G(‖S‖, W) + A ‖S‖ - M'`, where `A = (b - C - q m(b)) / b` makes the two sides agree at the exit
`‖S‖ = b √W`. The walk on the line of `S` is compared with this function, and the exact martingale
`s (3 W - s²)`, which is at least `W` between the two exits, controls the unbounded time.
-/

open Real Set

namespace UnknownHorizon

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem line_bound {C K b q M : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v) (hb : 0 < b)
    (hb2 : b ^ 2 ≤ 2) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (h0 : ∀ W, 16 ≤ W → -(q * √W) - M ≤ v 0 W) :
    ∃ M', 0 ≤ M' ∧ ∀ S W, 16 ≤ W → ‖S‖ ≤ b * √W →
      q * pot ‖S‖ W + (b - C - q * m b) / b * ‖S‖ - M' ≤ v S W := by
  set A := (b - C - q * m b) / b with hA
  have hAb : A * b = b - C - q * m b := div_mul_cancel₀ _ hb.ne'
  have hI : 0 ≤ expInt (b + 1) := expInt_nonneg (by linarith)
  have hqI := mul_nonneg hq hI
  set M₁ := M + 1 + 2 * q + |A| + q * expInt (b + 1) with hM₁
  -- the values near `0`
  have near : ∀ (S : Y) W, 16 ≤ W → ‖S‖ ≤ 1 → q * pot ‖S‖ W + A * ‖S‖ - M₁ ≤ v S W := by
    intro S W hW hS
    have h1 := hv.lip 0 S W (by linarith)
    rw [zero_sub, norm_neg] at h1
    have h2 := h0 W hW
    have h3 := mul_le_mul_of_nonneg_left (pot_le_near (by linarith : 1 ≤ W) (norm_nonneg S) hS) hq
    have h4 : A * ‖S‖ ≤ |A| := by
      calc A * ‖S‖ ≤ |A| * ‖S‖ := mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg S)
        _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left hS (abs_nonneg A)
        _ = |A| := mul_one _
    linarith
  -- the values beyond the exit
  have far : ∀ (S : Y) W, 16 ≤ W → b * √W ≤ ‖S‖ → ‖S‖ ≤ b * √W + 1 →
      q * pot ‖S‖ W + A * ‖S‖ - M₁ ≤ v S W := by
    intro S W hW hS hS'
    have h1 := hv.low S W (by linarith)
    have h2 := mul_le_mul_of_nonneg_left
      (pot_le_far (by linarith : 1 ≤ W) hb.le (norm_nonneg S) hS') hq
    have h3 : A * ‖S‖ ≤ A * (b * √W) + |A| := by
      have h4 : A * (‖S‖ - b * √W) ≤ |A| * 1 :=
        (mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)).trans
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg A))
      linarith
    have h4 : A * (b * √W) = (b - C - q * m b) * √W := by rw [← mul_assoc, hAb]
    nlinarith
  refine ⟨M₁ + 2 * q, by positivity, fun S W hW hS => ?_⟩
  rcases le_or_gt ‖S‖ 1 with hS1 | hS1
  · linarith [near S W hW hS1]
  have hS0 : 0 < ‖S‖ := by linarith
  set r := ‖S‖ with hr
  set u : Y := r⁻¹ • S with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hS0.ne']
  have hSu : S = r • u := by rw [hu, smul_smul, mul_inv_cancel₀ hS0.ne', one_smul]
  have c1 : ∀ j : ℤ, r + ((j + 1 : ℤ) : ℝ) = r + j + 1 := fun j => by push_cast; ring
  have c2 : ∀ j : ℤ, r + ((j - 1 : ℤ) : ℝ) = r + j - 1 := fun j => by push_cast; ring
  have c3 : ∀ n : ℕ, W + ((n + 1 : ℕ) : ℝ) = W + n + 1 := fun n => by push_cast; ring
  have hn : ∀ n : ℕ, 16 ≤ W + n := fun n => by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖s • u‖ = s := fun s hs => by
    rw [norm_smul, hu1, mul_one, norm_of_nonneg hs]
  have hsq : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ b * √(W + n) → s ^ 2 ≤ 2 * (W + n) := by
    intro n s hs0 hs
    have h1 : √(W + n) ^ 2 = W + n := sq_sqrt (by linarith [hn n])
    calc s ^ 2 ≤ (b * √(W + n)) ^ 2 := pow_le_pow_left₀ hs0 hs 2
      _ = b ^ 2 * (W + n) := by rw [mul_pow, h1]
      _ ≤ 2 * (W + n) := mul_le_mul_of_nonneg_right hb2 (by linarith [hn n])
  have key := comparison
    (f := fun j n => v ((r + j) • u) (W + n))
    (φ := fun j n => q * (pot (r + j) (W + n) - 5 / √(W + n)) + A * (r + j) - M₁)
    (ψ := fun j n => (r + j) * (3 * (W + n) - (r + j) ^ 2))
    (D := fun j n => 1 < r + j ∧ r + j < b * √(W + n))
    (R := fun j n => 0 ≤ r + j ∧ r + j ≤ b * √(W + n) + 1)
    (j := 0) (n := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Int.cast_zero, Nat.cast_zero, add_zero, ← hSu] at key
    have h1 : 5 / √W ≤ 2 := by
      have : (4 : ℝ) ≤ √W := le_sqrt_of_sq_le (by linarith)
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hq
    linarith
  · intro j n _ hd
    simp only [c1, c2, c3]
    have h1 : √(W + n) ≤ √(W + n + 1) := sqrt_le_sqrt (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hb.le
    exact ⟨⟨by linarith [hd.1], by linarith [hd.2]⟩, by linarith [hd.1], by linarith [hd.2]⟩
  · intro j n _ hd
    simp only [c1, c2, c3]
    have := hv.step ((r + j) • u) (W + n) u (by linarith [hn n]) hu1
    rwa [show (r + j + 1) • u = (r + j) • u + u by rw [add_smul _ 1, one_smul],
      show (r + j - 1) • u = (r + j) • u - u by rw [sub_smul _ 1, one_smul]]
  · intro j n _ hd
    simp only [c1, c2, c3]
    have h1 := mul_le_mul_of_nonneg_left (pot_step (by linarith [hn n] : 0 < W + n)
      (hsq n (r + j) (by linarith [hd.1]) hd.2.le)) hq
    linarith
  · intro j n _ _
    simp only [c1, c2, c3]
    refine le_of_eq ?_
    ring
  · intro j n hR hd
    beta_reduce at hR hd ⊢
    have hw := hn n
    have h5 : 0 ≤ q * (5 / √(W + n)) := by positivity
    have h4 : (4 : ℝ) ≤ √(W + n) := le_sqrt_of_sq_le (by linarith)
    have h6 : √(W + n) ^ 2 = W + n := sq_sqrt (by linarith)
    have hb3 : b ≤ 3 / 2 := by nlinarith
    constructor
    · rcases le_or_gt (r + j) 1 with h1 | h1
      · have := near ((r + j) • u) (W + n) hw (by rwa [hnorm _ hR.1])
        rw [hnorm _ hR.1] at this
        linarith
      · have h2 : b * √(W + n) ≤ r + j := by
          by_contra h3
          exact hd ⟨h1, not_le.1 h3⟩
        have := far ((r + j) • u) (W + n) hw (by rwa [hnorm _ hR.1]) (by rw [hnorm _ hR.1]; exact hR.2)
        rw [hnorm _ hR.1] at this
        linarith
    · refine mul_nonneg hR.1 ?_
      have h7 : (r + j) ^ 2 ≤ (b * √(W + n) + 1) ^ 2 := pow_le_pow_left₀ hR.1 hR.2 2
      have h8 : (b * √(W + n) + 1) ^ 2 ≤ 3 * √(W + n) ^ 2 := by
        have h9 : b ^ 2 * √(W + n) ^ 2 ≤ 2 * √(W + n) ^ 2 :=
          mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
        nlinarith
      rw [h6] at h8
      linarith
  · intro η hη
    obtain ⟨N, hN⟩ := exists_sqrt_le (q * expInt (b + 1)) (q * m b + |A| * b + C)
      (by linarith : 0 ≤ W) hη
    refine ⟨N, fun j n hNn _ hd => ?_⟩
    beta_reduce at hd ⊢
    have hw := hn n
    have hs0 : 0 ≤ r + j := by linarith [hd.1]
    have h1 := hN n hNn
    have h2 := hv.low ((r + j) • u) (W + n) (by linarith)
    rw [hnorm _ hs0] at h2
    have h3 := mul_le_mul_of_nonneg_left
      (pot_le_far (by linarith : 1 ≤ W + n) hb.le hs0 (by linarith [hd.2])) hq
    have h4 : A * (r + j) ≤ |A| * (b * √(W + n)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self A) hs0).trans
        (mul_le_mul_of_nonneg_left hd.2.le (abs_nonneg A))
    have h5 : 0 ≤ q * (5 / √(W + n)) := by positivity
    have h6 : W + n ≤ (r + j) * (3 * (W + n) - (r + j) ^ 2) := by
      have := hsq n (r + j) hs0 hd.2.le
      nlinarith [hd.1]
    have h7 : η * n ≤ η * ((r + j) * (3 * (W + n) - (r + j) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    have h8 : 0 ≤ M₁ := by positivity
    linarith
  · simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    exact ⟨hS0.le, by linarith⟩

end UnknownHorizon
