/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# From small steps to a step of any size

Let `v(t, w)` be defined for `|t| ≤ 1`, `w ≥ 0`, convex in the clock `w`, and suppose that a small step `± e` in `t`, with
`e²` on the clock, does not increase the mean of `v`, up to `o(e²)`. Then the step `± 1`, with `1` on the clock, does not
either (`strip`). The proof compares `v` with a polynomial `L` of degree 3 that small steps preserve and that is below
`v` for `t = ± 1`: `L` is affine in `w` there, tangent to `v` at `w = 1`.
-/

open Real Set Filter Topology

namespace HorizonPrices

/-- The polynomial: `c ± c'` at `t = ± 1`, `w = 1`, with slopes `s ± s'` in `w`, less `ε (1 - t²)`. -/
noncomputable def stripL (c c' s s' ε t w : ℝ) : ℝ :=
  c + c' * t + s * (w - t ^ 2) + s' * (t * (w - 1) + (t - t ^ 3) / 3) - ε * (1 - t ^ 2)

theorem stripL_step (c c' s s' ε t w e : ℝ) :
    (stripL c c' s s' ε (t + e) (w + e ^ 2) + stripL c c' s s' ε (t - e) (w + e ^ 2)) / 2
      = stripL c c' s s' ε t w + ε * e ^ 2 := by
  simp only [stripL]
  ring

theorem continuous_stripL (c c' s s' ε : ℝ) : Continuous fun z : ℝ × ℝ => stripL c c' s s' ε z.1 z.2 := by
  unfold stripL
  fun_prop

/-- **From small steps to the step `± 1`.** -/
theorem strip {v : ℝ → ℝ → ℝ} {A sp sm : ℝ} (hsp : sp < 0) (hsm : sm < 0)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (Icc (-1) 1 ×ˢ Ici 0))
    (hlow : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ w, 0 ≤ w → -(A * √(1 + w)) ≤ v t w)
    (hp : ∀ w, 0 ≤ w → v 1 1 + sp * (w - 1) ≤ v 1 w) (hm : ∀ w, 0 ≤ w → v (-1) 1 + sm * (w - 1) ≤ v (-1) w)
    (hstep : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ w, 0 ≤ w → ∀ ε > 0, ∃ᶠ e in 𝓝[>] (0 : ℝ),
      (v (t + e) (w + e ^ 2) + v (t - e) (w + e ^ 2)) / 2 < v t w + ε * e ^ 2) :
    (v 1 1 + v (-1) 1) / 2 ≤ v 0 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c := (v 1 1 + v (-1) 1) / 2 with hc
  set c' := (v 1 1 - v (-1) 1) / 2 with hc'
  set s := (sp + sm) / 2 with hs
  set s' := (sp - sm) / 2 with hs'
  set L : ℝ → ℝ → ℝ := stripL c c' s s' ε with hL
  by_contra hlt
  have hlt : v 0 0 < L 0 0 := by
    have : L 0 0 = c - ε := by simp [hL, stripL]
    linarith
  -- the difference is large when the clock is large
  set σ := min (-sp) (-sm) with hσ
  have hσ0 : 0 < σ := lt_min (by linarith) (by linarith)
  have hLle : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ w, 0 ≤ w → L t w ≤ |c| + |c'| + |s| + 2 * |s'| - σ * w := fun t ht w hw => by
    have ht1 : |t| ≤ 1 := abs_le.2 ht
    have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg t) ht1
    have e : L t w = c + c' * t - s * t ^ 2 + s' * (-t + (t - t ^ 3) / 3) - ε * (1 - t ^ 2) + (s + s' * t) * w := by
      simp only [hL, stripL]
      ring
    have h1 : (s + s' * t) * w ≤ -σ * w := by
      refine mul_le_mul_of_nonneg_right ?_ hw
      have h2 : s + s' * t = (1 + t) / 2 * sp + (1 - t) / 2 * sm := by rw [hs, hs']; ring
      have h3 : sp ≤ -σ := by linarith [min_le_left (-sp) (-sm)]
      have h4 : sm ≤ -σ := by linarith [min_le_right (-sp) (-sm)]
      have h5 := mul_le_mul_of_nonneg_left h3 (by linarith [ht.1] : 0 ≤ (1 + t) / 2)
      have h6 := mul_le_mul_of_nonneg_left h4 (by linarith [ht.2] : 0 ≤ (1 - t) / 2)
      rw [h2]
      linarith
    have b1 : c' * t ≤ |c'| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ht1
    have b2 : -(s * t ^ 2) ≤ |s| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_of_le_one_right (abs_nonneg _) ht2
    have b3 : s' * (-t + (t - t ^ 3) / 3) ≤ 2 * |s'| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm 2]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h7 : -t + (t - t ^ 3) / 3 = -(t * ((2 + t ^ 2) / 3)) := by ring
      rw [h7, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 + t ^ 2) / 3)]
      have h8 := mul_le_mul ht1 (by linarith : (2 + t ^ 2) / 3 ≤ 1) (by positivity) zero_le_one
      linarith
    have b4 : 0 ≤ ε * (1 - t ^ 2) := mul_nonneg hε.le (by linarith)
    rw [e]
    linarith [le_abs_self c]
  set M := |c| + |c'| + |s| + 2 * |s'| with hM
  have hM0 : 0 ≤ M := by positivity
  -- a clock beyond which the difference is positive
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ w, R ≤ w → A * √(1 + w) + M ≤ σ * w := by
    set B := |A| + M with hB
    have hB0 : 0 ≤ B := by positivity
    refine ⟨1 + 2 * (B / σ) ^ 2 + 1, by linarith [sq_nonneg (B / σ)], fun w hw => ?_⟩
    have hw1 : 1 ≤ w := by linarith [sq_nonneg (B / σ)]
    have h1 : 1 ≤ √(1 + w) := one_le_sqrt.2 (by linarith)
    have h2 : A * √(1 + w) + M ≤ B * √(1 + w) := by
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self A) (sqrt_nonneg (1 + w))
      have h4 := mul_le_mul_of_nonneg_left h1 hM0
      rw [hB, add_mul]
      linarith
    refine h2.trans ?_
    have h5 : B / σ * √(1 + w) ≤ w := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
      rw [mul_pow, sq_sqrt (by linarith)]
      have h6 : (B / σ) ^ 2 * (1 + w) ≤ (w / 2) * (2 * w) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith [h6, (by ring : w / 2 * (2 * w) = w ^ 2)]
    have h7 := mul_le_mul_of_nonneg_left h5 hσ0.le
    have h8 : σ * (B / σ * √(1 + w)) = B * √(1 + w) := by field_simp
    linarith
  -- the minimum
  set F : ℝ × ℝ → ℝ := fun z => v z.1 z.2 - L z.1 z.2 with hF
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) R) := isCompact_Icc.prod isCompact_Icc
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) R :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by linarith⟩⟩
  obtain ⟨⟨t, w⟩, ⟨ht, hw⟩, hmin⟩ := hK.exists_isMinOn ⟨_, h00⟩
    ((hcont.mono (prod_mono_right Icc_subset_Ici_self)).sub (continuous_stripL c c' s s' ε).continuousOn)
  simp only at ht hw
  have hmin' : ∀ t' ∈ Icc (-1 : ℝ) 1, ∀ w', 0 ≤ w' → v t w - L t w ≤ v t' w' - L t' w' := fun t' ht' w' hw' => by
    have h1 : v t w - L t w ≤ v 0 0 - L 0 0 := hmin h00
    rcases le_total w' R with h | h
    · exact hmin (⟨ht', hw', h⟩ : (t', w') ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) R)
    · have h2 := hLle t' ht' w' hw'
      have h3 := hlow t' ht' w' hw'
      have h4 := hR w' h
      linarith
  have hneg : v t w - L t w < 0 := by
    have h1 : v t w - L t w ≤ v 0 0 - L 0 0 := hmin h00
    linarith
  -- it is not at an end
  have e1 : ∀ w, L 1 w = v 1 1 + sp * (w - 1) := fun w => by
    simp only [hL, stripL, hc, hc', hs, hs']
    ring
  have e2 : ∀ w, L (-1) w = v (-1) 1 + sm * (w - 1) := fun w => by
    simp only [hL, stripL, hc, hc', hs, hs']
    ring
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl
      rw [e2] at hneg
      linarith [hm w hw.1]
    · rintro rfl
      rw [e1] at hneg
      linarith [hp w hw.1]
  -- a small step
  have hin : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 - t ∧ e < 1 + t :=
    ((gt_mem_nhds (by linarith [ht'.2] : (0 : ℝ) < 1 - t)).and
      (gt_mem_nhds (by linarith [ht'.1] : (0 : ℝ) < 1 + t))).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, h1, ⟨h2, h3⟩, (h4 : 0 < e)⟩ :=
    ((hstep t ht' w hw.1 ε hε).and_eventually (hin.and self_mem_nhdsWithin)).exists
  have h5 := hmin' (t + e) ⟨by linarith [ht'.1], by linarith⟩ (w + e ^ 2) (by linarith [hw.1, sq_nonneg e])
  have h6 := hmin' (t - e) ⟨by linarith, by linarith [ht'.2]⟩ (w + e ^ 2) (by linarith [hw.1, sq_nonneg e])
  have h7 := stripL_step c c' s s' ε t w e
  rw [← hL] at h7
  linarith

end HorizonPrices
