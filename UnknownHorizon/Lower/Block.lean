/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Lower.Line

@[expose] public section

/-!
# One block, and the contradiction

A block starts at `0` with the clock at `W`: the adversary walks along `u` to `± L₁ u`, then along `u'`
to `± L₂ u'`, with `L₁ ≈ x p √W` and `L₂ ≈ x p' √W`. If the value at `0` is at least `- q √W - M`, the
bound on lines at the four ends of the block improves `q` by a fixed `η > 0` (`block`). After finitely
many blocks `q < 0`, which contradicts the upper bound of the value (`IsValue.false`).
-/

open Real Set

namespace UnknownHorizon

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The walk along `u` until `± L u`, against affine bounds in time at the two ends. -/
theorem exit_interval {C K : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v) {S u : Y} (hu : ‖u‖ = 1) (L : ℕ)
    {W a a' l : ℝ} (hW : 0 ≤ W) (hl : 0 ≤ l)
    (h1 : ∀ n : ℕ, a - l * n ≤ v (S + (L : ℝ) • u) (W + n))
    (h2 : ∀ n : ℕ, a' - l * n ≤ v (S - (L : ℝ) • u) (W + n)) :
    (a + a') / 2 - l * L ^ 2 ≤ v S W := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h1 := h1 0
    have h2 := h2 0
    simp only [Nat.cast_zero, zero_smul, add_zero, sub_zero, mul_zero] at h1 h2
    simp only [Nat.cast_zero]
    linarith
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have c1 : ∀ j : ℤ, ((j + 1 : ℤ) : ℝ) = j + 1 := fun j => by push_cast; ring
  have c2 : ∀ j : ℤ, ((j - 1 : ℤ) : ℝ) = j - 1 := fun j => by push_cast; ring
  have c3 : ∀ n : ℕ, W + ((n + 1 : ℕ) : ℝ) = W + n + 1 := fun n => by push_cast; ring
  have c4 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = n + 1 := fun n => by push_cast; ring
  have hn : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have key := comparison
    (f := fun j n => v (S + (j : ℝ) • u) (W + n))
    (φ := fun j n => (a + a') / 2 + (a - a') / (2 * L) * j - l * (n + L ^ 2 - (j : ℝ) ^ 2))
    (ψ := fun j n => n + (L : ℝ) ^ 2 - (j : ℝ) ^ 2)
    (D := fun j _ => -(L : ℤ) < j ∧ j < L)
    (R := fun j _ => -(L : ℤ) ≤ j ∧ j ≤ L)
    (j := 0) (n := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Int.cast_zero, Nat.cast_zero, add_zero, zero_smul, mul_zero] at key
    linarith
  · intro j n _ hd
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · intro j n _ _
    simp only [c1, c2, c3]
    have := hv.step (S + (j : ℝ) • u) (W + n) u (by linarith [hn n]) hu
    rwa [show S + ((j : ℝ) + 1) • u = S + (j : ℝ) • u + u by rw [add_smul _ 1, one_smul, add_assoc],
      show S + ((j : ℝ) - 1) • u = S + (j : ℝ) • u - u by rw [sub_smul _ 1, one_smul, add_sub_assoc]]
  · intro j n _ _
    simp only [c1, c2, c4]
    refine le_of_eq ?_
    ring
  · intro j n _ _
    simp only [c1, c2, c4]
    refine le_of_eq ?_
    ring
  · intro j n hR hd
    beta_reduce at hR hd ⊢
    have : j = L ∨ j = -(L : ℤ) := by omega
    rcases this with rfl | rfl
    · have h3 : (a - a') / (2 * L) * L = (a - a') / 2 := by field_simp
      simp only [Int.cast_natCast]
      exact ⟨by linarith [h1 n], by linarith [hn n]⟩
    · have h3 : (a - a') / (2 * L) * (-(L : ℝ)) = -((a - a') / 2) := by field_simp
      simp only [Int.cast_neg, Int.cast_natCast, neg_smul, neg_sq, ← sub_eq_add_neg]
      exact ⟨by linarith [h2 n], by linarith [hn n]⟩
  · intro η hη
    obtain ⟨N, hN⟩ := exists_sqrt_le (|a| + |a'|) C hW hη
    refine ⟨N, fun j n hNn hR _ => ?_⟩
    beta_reduce at hR ⊢
    have h3 := hN n hNn
    have h4 := hv.low (S + (j : ℝ) • u) (W + n) (by linarith [hn n])
    have h5 := norm_nonneg (S + (j : ℝ) • u)
    have j1 : -(L : ℝ) ≤ j := by exact_mod_cast hR.1
    have j2 : (j : ℝ) ≤ L := by exact_mod_cast hR.2
    have h6 : 0 ≤ (L : ℝ) ^ 2 - (j : ℝ) ^ 2 := by nlinarith
    have h7 := mul_nonneg hl (by linarith [hn n] : 0 ≤ (n : ℝ) + L ^ 2 - (j : ℝ) ^ 2)
    have h8 := mul_nonneg hη.le h6
    have h9 : (a - a') / (2 * L) * j ≤ |a - a'| / 2 := by
      have h10 : (a - a') / (2 * L) * j = (a - a') * (j / L) / 2 := by field_simp
      have h11 : |(j : ℝ) / L| ≤ 1 := by
        rw [abs_div, abs_of_pos hL', div_le_one hL']
        exact abs_le.2 ⟨j1, j2⟩
      have h12 : (a - a') * (j / L) ≤ |a - a'| * 1 :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h11 (abs_nonneg _))
      linarith
    have h10 := abs_sub a a'
    have h11 := le_abs_self a
    have h12 := le_abs_self a'
    linarith
  · simp

/-- `√(W + n)` and its inverse against their tangents. -/
theorem sqrt_tangent {W : ℝ} (hW : 0 < W) {n : ℝ} (hn : 0 ≤ n) :
    √(W + n) ≤ √W + n / (2 * √W) ∧ 1 / √W - n / (2 * W * √W) ≤ 1 / √(W + n) := by
  have hr : 0 < √W := sqrt_pos.2 hW
  have hr' : 0 < √(W + n) := sqrt_pos.2 (by linarith)
  have e : √W ^ 2 = W := sq_sqrt hW.le
  have h1 : √(W + n) ≤ √W + n / (2 * √W) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : (√W + n / (2 * √W)) ^ 2 = √W ^ 2 + n + (n / (2 * √W)) ^ 2 := by
      field_simp
      ring
    rw [h2, e]
    linarith [sq_nonneg (n / (2 * √W))]
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀ hr']
  have h3 : 1 / √W - n / (2 * W * √W) = 1 / √W * (1 - n / (2 * W)) := by field_simp
  rw [h3]
  rcases le_or_gt (1 - n / (2 * W)) 0 with h4 | h4
  · have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / √W) h4
    nlinarith
  · calc 1 / √W * (1 - n / (2 * W)) * √(W + n)
        ≤ 1 / √W * (1 - n / (2 * W)) * (√W + n / (2 * √W)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 - n / (2 * W)) * (1 + n / (2 * √W ^ 2)) := by field_simp
      _ = 1 - (n / (2 * W)) ^ 2 := by rw [e]; ring
      _ ≤ 1 := by linarith [sq_nonneg (n / (2 * W))]

/-- The bound on lines at a point of norm `x R √W`, against its tangent in the time `n`. -/
theorem corner_le {q W n x R κ A : ℝ} (hq : 0 ≤ q) (hW : 0 < W) (hn : 0 ≤ n)
    (hR : R ^ 2 ≤ 2 * (1 + κ)) :
    √W * (-q + q * x ^ 2 * R ^ 2 / 2 + A * x * R) - q / (2 * √W) * (1 + x ^ 2 * (1 + κ)) * n
      ≤ q * pot (x * √W * R) (W + n) + A * (x * √W * R) := by
  have hr : 0 < √W := sqrt_pos.2 hW
  have e : √W ^ 2 = W := sq_sqrt hW.le
  obtain ⟨t1, t2⟩ := sqrt_tangent hW hn
  have h3 := le_pot (x * √W * R) (by linarith : 0 < W + n)
  have h4 : √W * (x ^ 2 * R ^ 2 / 2) - n / (2 * √W) * (x ^ 2 * (1 + κ))
      ≤ (x * √W * R) ^ 2 / (2 * √(W + n)) := by
    have h5 : (x * √W * R) ^ 2 / (2 * √(W + n)) = (x * √W * R) ^ 2 / 2 * (1 / √(W + n)) := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ (x * √W * R) ^ 2 / 2)
    have h7 : (x * √W * R) ^ 2 / 2 * (1 / √W - n / (2 * W * √W))
        = √W * (x ^ 2 * R ^ 2 / 2) - n / (2 * √W) * (x ^ 2 * (R ^ 2 / 2)) := by
      rw [show 2 * W * √W = 2 * √W ^ 2 * √W by rw [e]]
      field_simp
    have h8 : n / (2 * √W) * (x ^ 2 * (R ^ 2 / 2)) ≤ n / (2 * √W) * (x ^ 2 * (1 + κ)) := by
      gcongr
      linarith
    rw [h5]
    linarith
  have h5 : -√W - n / (2 * √W) + (√W * (x ^ 2 * R ^ 2 / 2) - n / (2 * √W) * (x ^ 2 * (1 + κ)))
      ≤ pot (x * √W * R) (W + n) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hq
  have h7 : q / (2 * √W) * (1 + x ^ 2 * (1 + κ)) * n
      = q * (n / (2 * √W) + n / (2 * √W) * (x ^ 2 * (1 + κ))) := by field_simp
  rw [h7]
  linarith

/-- The rounding of the lengths of the two walks costs at most `2`. -/
theorem round_le {C K : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v) {u u' : Y} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) {α α' β β' σ σ' W a : ℝ} (hW : 0 ≤ W) (h1 : β ≤ α) (h2 : α ≤ β + 1)
    (h1' : β' ≤ α') (h2' : α' ≤ β' + 1) (hσ : |σ| = 1) (hσ' : |σ'| = 1)
    (ha : a ≤ v ((σ * α) • u + (σ' * α') • u') W) :
    a - 2 ≤ v (σ • β • u + σ' • β' • u') W := by
  have h3 := hv.lip ((σ * α) • u + (σ' * α') • u') (σ • β • u + σ' • β' • u') W hW
  have h4 : (σ * α) • u + (σ' * α') • u' - (σ • β • u + σ' • β' • u')
      = (σ * (α - β)) • u + (σ' * (α' - β')) • u' := by module
  have h5 : ‖(σ * (α - β)) • u + (σ' * (α' - β')) • u'‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hu, hu', norm_mul, norm_mul, norm_eq_abs σ, norm_eq_abs σ', hσ, hσ',
      norm_of_nonneg (by linarith), norm_of_nonneg (by linarith)]
    linarith
  rw [h4] at h3
  linarith

/-- The two walks of a block, the bounds at its four ends being affine in the time. -/
theorem two_walks {C K : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v) {u u' : Y} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) (L L' : ℕ) {W a a' l : ℝ} (hW : 0 ≤ W) (hl : 0 ≤ l)
    (hP : ∀ n : ℕ, ∀ σ : ℝ, |σ| = 1 → a - l * n ≤ v (σ • (L : ℝ) • u + σ • (L' : ℝ) • u') (W + n))
    (hQ : ∀ n : ℕ, ∀ σ : ℝ, |σ| = 1 →
      a' - l * n ≤ v (σ • (L : ℝ) • u + (-σ) • (L' : ℝ) • u') (W + n)) :
    (a + a') / 2 - l * ((L : ℝ) ^ 2 + (L' : ℝ) ^ 2) ≤ v 0 W := by
  have hcast : ∀ n k : ℕ, W + (n : ℝ) + k = W + ((n + k : ℕ) : ℝ) := fun n k => by push_cast; ring
  have w1 : ∀ n : ℕ, (a + a') / 2 - l * L' ^ 2 - l * n ≤ v (0 + (L : ℝ) • u) (W + n) := by
    intro n
    have := exit_interval hv (S := 0 + (L : ℝ) • u) hu' L' (W := W + n) (a := a - l * n)
      (a' := a' - l * n) (by positivity) hl (fun k => ?_) (fun k => ?_)
    · linarith
    · have h1 := hP (n + k) 1 abs_one
      rw [one_smul, one_smul] at h1
      rw [zero_add, hcast]
      push_cast at h1 ⊢
      linarith
    · have h1 := hQ (n + k) 1 abs_one
      rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at h1
      rw [zero_add, hcast]
      push_cast at h1 ⊢
      linarith
  have w2 : ∀ n : ℕ, (a + a') / 2 - l * L' ^ 2 - l * n ≤ v (0 - (L : ℝ) • u) (W + n) := by
    intro n
    have := exit_interval hv (S := 0 - (L : ℝ) • u) hu' L' (W := W + n) (a := a' - l * n)
      (a' := a - l * n) (by positivity) hl (fun k => ?_) (fun k => ?_)
    · linarith
    · have h1 := hQ (n + k) (-1) (by rw [abs_neg, abs_one])
      rw [neg_neg, one_smul, neg_one_smul] at h1
      rw [zero_sub, hcast]
      push_cast at h1 ⊢
      linarith
    · have h1 := hP (n + k) (-1) (by rw [abs_neg, abs_one])
      rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg] at h1
      rw [zero_sub, hcast]
      push_cast at h1 ⊢
      linarith
  have w3 := exit_interval hv (S := 0) hu L hW hl w1 w2
  linarith

/-- The four ends of a block, and the length of its two walks. -/
theorem block_arith {q W x κ A P Q M₁ N η l : ℝ} (hq : 0 ≤ q) (hW : 0 < W) (hκ0 : 0 ≤ 1 + κ)
    (hκ : P ^ 2 + Q ^ 2 = 2 * (1 + κ)) (hl : l = q / (2 * √W) * (1 + x ^ 2 * (1 + κ)))
    (hN : N ≤ x ^ 2 * W)
    (hη : η ≤ q * (x ^ 2 / 2 * (κ - x ^ 2 * (1 + κ))) + A * (x * ((P + Q) / 2))) :
    -((q - η) * √W) - (M₁ + 2) ≤
      ((√W * (-q + q * x ^ 2 * P ^ 2 / 2 + A * x * P) - M₁ - 2)
        + (√W * (-q + q * x ^ 2 * Q ^ 2 / 2 + A * x * Q) - M₁ - 2)) / 2 - l * N := by
  have hr : 0 < √W := sqrt_pos.2 hW
  have e : √W ^ 2 = W := sq_sqrt hW.le
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have h1 : l * N ≤ √W * (q * x ^ 2 * (1 + x ^ 2 * (1 + κ)) / 2) := by
    refine (mul_le_mul_of_nonneg_left hN hl0).trans (le_of_eq ?_)
    rw [hl, show x ^ 2 * W = x ^ 2 * √W ^ 2 by rw [e]]
    field_simp
  have h2 : ((√W * (-q + q * x ^ 2 * P ^ 2 / 2 + A * x * P) - M₁ - 2)
        + (√W * (-q + q * x ^ 2 * Q ^ 2 / 2 + A * x * Q) - M₁ - 2)) / 2
      = √W * (-q + q * x ^ 2 * (1 + κ) / 2 + A * (x * ((P + Q) / 2))) - M₁ - 2 := by
    have h3 : 1 + κ = (P ^ 2 + Q ^ 2) / 2 := by linarith
    rw [h3]
    ring
  have h3 := mul_le_mul_of_nonneg_left hη hr.le
  rw [h2]
  linarith

/-- One block. `P` and `Q` are the norms of `p u + p' u'` and `p u - p' u'`. -/
theorem block {C K b q M p p' x κ η : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v) (hb : 0 < b)
    (hb2 : b ^ 2 ≤ 2) (hq : 0 ≤ q) (hM : 0 ≤ M) {u u' : Y} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hpp : p ^ 2 + p' ^ 2 = 1)
    (hκ : ‖p • u + p' • u'‖ ^ 2 + ‖p • u - p' • u'‖ ^ 2 = 2 * (1 + κ)) (hx : 0 < x) (hxb : 2 * x ≤ b)
    (hη : η ≤ q * (x ^ 2 / 2 * (κ - x ^ 2 * (1 + κ)))
      + (b - C - q * m b) / b * (x * ((‖p • u + p' • u'‖ + ‖p • u - p' • u'‖) / 2)))
    (h0 : ∀ W, 16 ≤ W → -(q * √W) - M ≤ v 0 W) :
    ∃ M', 0 ≤ M' ∧ ∀ W, 16 ≤ W → -((q - η) * √W) - M' ≤ v 0 W := by
  obtain ⟨M₁, hM₁, hline⟩ := line_bound hv hb hb2 hq hM h0
  set A := (b - C - q * m b) / b with hA
  set P := ‖p • u + p' • u'‖ with hP
  set Q := ‖p • u - p' • u'‖ with hQ
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  have hp1 : p ≤ 1 := by nlinarith
  have hp1' : p' ≤ 1 := by nlinarith
  have n1 : ‖p • u‖ = p := by rw [norm_smul, hu, mul_one, norm_of_nonneg hp]
  have n2 : ‖p' • u'‖ = p' := by rw [norm_smul, hu', mul_one, norm_of_nonneg hp']
  have hP2 : P ≤ 2 := by linarith [norm_add_le (p • u) (p' • u')]
  have hQ2 : Q ≤ 2 := by linarith [norm_sub_le (p • u) (p' • u')]
  have hPκ : P ^ 2 ≤ 2 * (1 + κ) := by linarith [sq_nonneg Q]
  have hQκ : Q ^ 2 ≤ 2 * (1 + κ) := by linarith [sq_nonneg P]
  have hκ0 : 0 ≤ 1 + κ := by linarith [sq_nonneg P]
  refine ⟨M₁ + 2, by linarith, fun W hW => ?_⟩
  have hW0 : 0 < W := by linarith
  have hr : 0 < √W := sqrt_pos.2 hW0
  have e : √W ^ 2 = W := sq_sqrt hW0.le
  set l := q / (2 * √W) * (1 + x ^ 2 * (1 + κ)) with hl
  have hl0 : 0 ≤ l := by positivity
  set ρ := x * √W with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- the value at a point of norm `ρ R`
  have corner : ∀ (R : ℝ) (S : Y) (n : ℕ), 0 ≤ R → R ≤ 2 → R ^ 2 ≤ 2 * (1 + κ) → ‖S‖ = ρ * R →
      √W * (-q + q * x ^ 2 * R ^ 2 / 2 + A * x * R) - M₁ - l * n ≤ v S (W + n) := by
    intro R S n hR0 hR2 hRκ hS
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hrt : √W ≤ √(W + n) := sqrt_le_sqrt (by linarith)
    have h1 : ρ * R ≤ b * √(W + n) := by
      calc ρ * R ≤ ρ * 2 := mul_le_mul_of_nonneg_left hR2 hρ0
        _ = 2 * x * √W := by rw [hρ]; ring
        _ ≤ b * √(W + n) := mul_le_mul hxb hrt hr.le hb.le
    have h2 := hline S (W + n) (by linarith) (by rw [hS]; exact h1)
    rw [hS] at h2
    have h3 := corner_le (A := A) (x := x) hq hW0 hn hRκ
    linarith
  -- rounding
  set L₁ := ⌊ρ * p⌋₊ with hL₁
  set L₂ := ⌊ρ * p'⌋₊ with hL₂
  have f1 : (L₁ : ℝ) ≤ ρ * p := Nat.floor_le (by positivity)
  have f2 : ρ * p < L₁ + 1 := Nat.lt_floor_add_one _
  have g1 : (L₂ : ℝ) ≤ ρ * p' := Nat.floor_le (by positivity)
  have g2 : ρ * p' < L₂ + 1 := Nat.lt_floor_add_one _
  have hs : ∀ σ σ' : ℝ, (σ * (ρ * p)) • u + (σ' * (ρ * p')) • u'
      = ρ • (σ • p • u + σ' • p' • u') := fun σ σ' => by module
  set a := √W * (-q + q * x ^ 2 * P ^ 2 / 2 + A * x * P) - M₁ - 2 with ha
  set a' := √W * (-q + q * x ^ 2 * Q ^ 2 / 2 + A * x * Q) - M₁ - 2 with ha'
  have cP : ∀ n : ℕ, ∀ σ : ℝ, |σ| = 1 →
      a - l * n ≤ v (σ • (L₁ : ℝ) • u + σ • (L₂ : ℝ) • u') (W + n) := by
    intro n σ hσ
    have h1 := round_le hv hu hu' (by positivity : 0 ≤ W + n) f1 f2.le g1 g2.le hσ hσ
      (corner P _ n hP0 hP2 hPκ (by
      rw [hs, ← smul_add, norm_smul, norm_smul, norm_eq_abs σ, hσ, one_mul, norm_of_nonneg hρ0]))
    linarith
  have cQ : ∀ n : ℕ, ∀ σ : ℝ, |σ| = 1 →
      a' - l * n ≤ v (σ • (L₁ : ℝ) • u + (-σ) • (L₂ : ℝ) • u') (W + n) := by
    intro n σ hσ
    have h1 := round_le hv hu hu' (by positivity : 0 ≤ W + n) f1 f2.le g1 g2.le hσ
      (by rwa [abs_neg] : |(-σ)| = 1) (corner Q _ n hQ0 hQ2 hQκ (by
      rw [hs, neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul, norm_smul, norm_eq_abs σ, hσ, one_mul,
        norm_of_nonneg hρ0]))
    linarith
  have h2 : (L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2 ≤ x ^ 2 * W := by
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg L₁) f1 2
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg L₂) g1 2
    calc (L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2 ≤ (ρ * p) ^ 2 + (ρ * p') ^ 2 := add_le_add h3 h4
      _ = ρ ^ 2 * (p ^ 2 + p' ^ 2) := by ring
      _ = x ^ 2 * W := by rw [hpp, mul_one, hρ, mul_pow, e]
  exact (block_arith hq hW0 hκ0 hκ hl h2 hη).trans (two_walks hv hu hu' L₁ L₂ hW0.le hl0 cP cQ)

omit [NormedSpace ℝ Y] in
/-- A nonnegative slope at `0` contradicts the upper bound of the value. -/
theorem IsValue.not_neg {C K q M : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v) (hq : q < 0)
    (h0 : ∀ W, 16 ≤ W → -(q * √W) - M ≤ v 0 W) : False := by
  set t := (K + M + 1) / (-q) with ht
  have h1 := h0 (16 + t ^ 2) (by linarith [sq_nonneg t])
  have h2 := hv.le (16 + t ^ 2) (by positivity)
  have h3 : t ≤ √(16 + t ^ 2) := le_sqrt_of_sq_le (by linarith)
  have h4 : t * (-q) = K + M + 1 := div_mul_cancel₀ _ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ -q)]

/-- The contradiction: no value has a block with a gain `η > 0` valid for every `q ∈ [0, C]`. -/
theorem IsValue.false {C K b p p' x κ η : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v) (hb : 0 < b)
    (hb2 : b ^ 2 ≤ 2) {u u' : Y} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hpp : p ^ 2 + p' ^ 2 = 1)
    (hκ : ‖p • u + p' • u'‖ ^ 2 + ‖p • u - p' • u'‖ ^ 2 = 2 * (1 + κ)) (hx : 0 < x) (hxb : 2 * x ≤ b)
    (hη0 : 0 < η)
    (hη : ∀ q, 0 ≤ q → q ≤ C → η ≤ q * (x ^ 2 / 2 * (κ - x ^ 2 * (1 + κ)))
      + (b - C - q * m b) / b * (x * ((‖p • u + p' • u'‖ + ‖p • u - p' • u'‖) / 2))) : False := by
  have key : ∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ W, 16 ≤ W → -((C - k * η) * √W) - M ≤ v 0 W := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, le_rfl, fun W hW => ?_⟩
      have := hv.low 0 W (by linarith)
      rw [norm_zero] at this
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      linarith
    | succ k ih =>
      obtain ⟨M, hM, h0⟩ := ih
      rcases lt_or_ge (C - k * η) 0 with h1 | h1
      · exact (hv.not_neg h1 h0).elim
      · have h2 : 0 ≤ (k : ℝ) * η := by positivity
        obtain ⟨M', hM', h3⟩ := block hv hb hb2 h1 hM hu hu' hp hp' hpp hκ hx hxb
          (hη _ h1 (by linarith)) h0
        refine ⟨M', hM', fun W hW => ?_⟩
        have h4 : C - ((k + 1 : ℕ) : ℝ) * η = C - k * η - η := by push_cast; ring
        rw [h4]
        exact h3 W hW
  obtain ⟨k, hk⟩ := exists_nat_gt (C / η)
  obtain ⟨M, _, h0⟩ := key k
  rw [div_lt_iff₀ hη0] at hk
  exact hv.not_neg (by linarith) h0

end UnknownHorizon
