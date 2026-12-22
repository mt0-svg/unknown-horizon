/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Kummer
public import UnknownHorizon.Lower.Block

@[expose] public section

/-!
# The choice of the block

Below `γ` one direction is enough. From `γ` on, the block uses a pair `u, u'` whose defect `κ` of the
parallelogram identity satisfies `C < γ + κ^(3/2)/19`, with `b = γ + κ^(3/2)/19` and a block of size
`x = √κ / (2 √(1 + κ))`. Conclusion (`exists_regret_gt`): against every learner, for every
`C < γ + κ(Y)^(3/2)/19` and every `K`, some finite sequence of losses of norm `1` has regret above
`C √T + K`.
-/

open Real Set Finset

namespace UnknownHorizon

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! ## The defect -/

omit [NormedSpace ℝ Y] in
theorem parallelogram_le_two (x y : Y) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

omit [NormedSpace ℝ Y] in
theorem defect_bddAbove : BddAbove (Set.range fun p : Y × Y =>
    (‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2) / (2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact div_le_of_le_mul₀ (by positivity) zero_le_two (parallelogram_le_two p.1 p.2)

omit [NormedSpace ℝ Y] in
/-- The defect bounds every pair. -/
theorem parallelogram_le_defect (x y : Y) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * (1 + defect Y) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 := le_ciSup (defect_bddAbove (Y := Y)) (x, y)
  have h2 : (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) ≤ 1 + defect Y := by
    rw [defect]
    linarith
  rcases (by positivity : 0 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2).eq_or_lt with h3 | h3
  · have h4 := parallelogram_le_two x y
    have h5 : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 := by linarith
    rw [h5]
    linarith
  · rw [div_le_iff₀ h3] at h2
    linarith

theorem defect_nonneg [Nontrivial Y] : 0 ≤ defect Y := by
  obtain ⟨e, he⟩ := exists_norm_eq Y (zero_le_one (α := ℝ))
  have h := parallelogram_le_defect e 0
  rw [add_zero, sub_zero, he, norm_zero] at h
  linarith

/-- A pair of unit vectors and weights with a defect above any number below the supremum. -/
theorem exists_pair {κ₀ : ℝ} (h0 : 0 ≤ κ₀) (h : κ₀ < defect Y) :
    ∃ (u u' : Y) (p p' κ : ℝ), ‖u‖ = 1 ∧ ‖u'‖ = 1 ∧ 0 ≤ p ∧ 0 ≤ p' ∧ p ^ 2 + p' ^ 2 = 1 ∧
      κ₀ < κ ∧ κ ≤ 1 ∧ ‖p • u + p' • u'‖ ^ 2 + ‖p • u - p' • u'‖ ^ 2 = 2 * (1 + κ) := by
  have h1 : κ₀ + 1 < ⨆ p : Y × Y,
      (‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2) / (2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) := by
    rw [defect] at h
    linarith
  obtain ⟨⟨x, y⟩, hxy⟩ := exists_lt_of_lt_ciSup h1
  dsimp only at hxy
  have hx : x ≠ 0 := by
    rintro rfl
    rcases eq_or_ne y 0 with rfl | hy
    · simp at hxy
      linarith
    · have : 0 < ‖y‖ ^ 2 := by positivity
      rw [zero_add, zero_sub, norm_neg, norm_zero, lt_div_iff₀ (by positivity)] at hxy
      nlinarith
  have hy : y ≠ 0 := by
    rintro rfl
    have : 0 < ‖x‖ ^ 2 := by positivity
    rw [add_zero, sub_zero, norm_zero, lt_div_iff₀ (by positivity)] at hxy
    nlinarith
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set s := √(‖x‖ ^ 2 + ‖y‖ ^ 2) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have e : s ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := sq_sqrt (by positivity)
  set r := (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) with hr
  have hr2 : r ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (parallelogram_le_two x y)
  have hrs : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * r * s ^ 2 := by
    rw [hr, e]
    field_simp
  have k1 : (‖x‖ / s) • ‖x‖⁻¹ • x = s⁻¹ • x := by
    rw [smul_smul]
    congr 1
    field_simp
  have k2 : (‖y‖ / s) • ‖y‖⁻¹ • y = s⁻¹ • y := by
    rw [smul_smul]
    congr 1
    field_simp
  refine ⟨‖x‖⁻¹ • x, ‖y‖⁻¹ • y, ‖x‖ / s, ‖y‖ / s, r - 1, ?_, ?_, by positivity, by positivity, ?_,
    by linarith, by linarith, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  · rw [div_pow, div_pow, ← add_div, ← e, div_self (by positivity)]
  · rw [k1, k2, ← smul_add, ← smul_sub, norm_smul, norm_smul, norm_inv, norm_of_nonneg hs0.le,
      mul_pow, mul_pow, ← mul_add, hrs]
    field_simp
    ring

/-! ## The contradiction -/

/-- One direction: no value for `C < γ`. -/
theorem IsValue.false_of_lt_gamma [Nontrivial Y] {C K : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v)
    (hC : 0 ≤ C) (h : C < gamma) : False := by
  obtain ⟨e, he⟩ := exists_norm_eq Y (zero_le_one (α := ℝ))
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt h one_lt_gamma)
  have hCb : C < b := (le_max_left _ _).trans_lt hb1
  have h1b : 1 < b := (le_max_right _ _).trans_lt hb1
  have hb0 : 0 < b := by linarith
  have hbs : b ^ 2 ≤ 2 := by nlinarith [gamma_sq_lt]
  have hmb : m b < 0 := (m_neg_iff hb0.le).2 hb2
  set a := (b - C) / b with ha
  have ha0 : 0 < a := div_pos (by linarith) hb0
  have ha1 : a ≤ 1 := (div_le_one hb0).2 (by linarith)
  refine hv.false (b := b) (p := 1) (p' := 0) (x := a / 2) (κ := 0) (η := a ^ 2 / 4) hb0 hbs he he
    zero_le_one le_rfl (by norm_num) ?_ (by linarith) (by linarith) (by positivity) fun q hq hqC => ?_
  · simp only [one_smul, zero_smul, add_zero, sub_zero, he]
    norm_num
  · simp only [one_smul, zero_smul, add_zero, sub_zero, he]
    have h1 : (b - C - q * m b) / b = a + q * (-m b / b) := by rw [ha]; field_simp; ring
    have h2 : 0 ≤ q * (-m b / b) := mul_nonneg hq (div_nonneg (by linarith) hb0.le)
    have h3 : q ≤ 2 := by nlinarith
    have h4 : a ^ 4 ≤ a ^ 2 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
    have h5 : q * a ^ 4 ≤ 2 * a ^ 2 := mul_le_mul h3 h4 (by positivity) (by norm_num)
    rw [h1]
    nlinarith [mul_nonneg h2 ha0.le]

/-- `m(b)/b` at `b = γ + t³/19`. -/
theorem m_div_le {b t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hb : b = gamma + t ^ 3 / 19) :
    b ^ 2 ≤ 2 ∧ m b / b ≤ 3 * t ^ 3 / 32 := by
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht1
  have ht30 : 0 < t ^ 3 := by positivity
  have hγ := gamma_bounds
  have hb0 : 0 < b := by linarith
  have hbs : b ^ 2 ≤ 2 := by nlinarith
  refine ⟨hbs, ?_⟩
  have hI : expInt b ≤ 2.071 :=
    (strictMono_expInt.monotone (le_sqrt_of_sq_le hbs)).trans expInt_sqrt_two_lt.le
  have h1 := tangent_le hasDerivAt_m strictMono_expInt.monotone b gamma
  rw [m_gamma] at h1
  have h2 : expInt b * (t ^ 3 / 19) ≤ 2.071 * (t ^ 3 / 19) :=
    mul_le_mul_of_nonneg_right hI (by positivity)
  have h3 : expInt b * (gamma - b) = -(expInt b * (t ^ 3 / 19)) := by rw [hb]; ring
  have h4 : t ^ 3 * 1.3 ≤ t ^ 3 * b := mul_le_mul_of_nonneg_left (by linarith) ht30.le
  rw [div_le_iff₀ hb0]
  linarith

/-- The mean `E` of the norms of `p u ± p' u'`: `1/2 ≤ E` and `E² ≤ 1 + κ`. -/
theorem mean_norm {u u' : Y} {p p' κ : ℝ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hp : 0 ≤ p)
    (hp' : 0 ≤ p') (hpp : p ^ 2 + p' ^ 2 = 1)
    (hκ : ‖p • u + p' • u'‖ ^ 2 + ‖p • u - p' • u'‖ ^ 2 = 2 * (1 + κ)) :
    1 / 2 ≤ (‖p • u + p' • u'‖ + ‖p • u - p' • u'‖) / 2 ∧
      ((‖p • u + p' • u'‖ + ‖p • u - p' • u'‖) / 2) ^ 2 ≤ 1 + κ := by
  have h1 : 2 * p ≤ ‖p • u + p' • u'‖ + ‖p • u - p' • u'‖ := by
    have h2 := norm_add_le (p • u + p' • u') (p • u - p' • u')
    have h3 : p • u + p' • u' + (p • u - p' • u') = (2 * p) • u := by module
    rwa [h3, norm_smul, hu, mul_one, norm_of_nonneg (by positivity)] at h2
  have h1' : 2 * p' ≤ ‖p • u + p' • u'‖ + ‖p • u - p' • u'‖ := by
    have h2 := norm_sub_le (p • u + p' • u') (p • u - p' • u')
    have h3 : p • u + p' • u' - (p • u - p' • u') = (2 * p') • u' := by module
    rwa [h3, norm_smul, hu', mul_one, norm_of_nonneg (by positivity)] at h2
  have h4 : 1 ≤ p + p' := by
    by_contra h
    nlinarith [mul_nonneg hp hp']
  refine ⟨by linarith, ?_⟩
  linarith [sq_nonneg (‖p • u + p' • u'‖ - ‖p • u - p' • u'‖)]

/-- The size `x` of the block, `x √(1 + t²) = t/2`, against the loss `μ E`. -/
theorem loss_le {t w x μ E : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hw0 : 0 < w) (hw2 : w ^ 2 = 1 + t ^ 2)
    (hxw : x * w = t / 2) (hμ : μ ≤ 3 * t ^ 3 / 32) (hE0 : 0 ≤ E) (hE : E ≤ w) :
    μ * E ≤ 3 * t ^ 2 * x / 8 := by
  have h1 : μ * E ≤ 3 * t ^ 3 / 32 * w := mul_le_mul hμ hE hE0 (by positivity)
  have h2 : 3 * t ^ 2 * x / 8 * w = 3 * t ^ 3 / 16 := by
    rw [show 3 * t ^ 2 * x / 8 * w = 3 * t ^ 2 / 8 * (x * w) by ring, hxw]
    ring
  have h3 : 3 * t ^ 3 / 32 * w * w ≤ 3 * t ^ 3 / 32 * 2 := by
    rw [mul_assoc, ← sq, hw2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  refine h1.trans (le_of_mul_le_mul_right ?_ hw0)
  rw [h2]
  linarith

/-- Two directions with a defect `κ = t²`: no value for `C < γ + κ^(3/2)/19`. -/
theorem IsValue.false_of_pair {C K : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v)
    {u u' : Y} {p p' t : ℝ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hpp : p ^ 2 + p' ^ 2 = 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hκ : ‖p • u + p' • u'‖ ^ 2 + ‖p • u - p' • u'‖ ^ 2 = 2 * (1 + t ^ 2))
    (h : C < gamma + t ^ 3 / 19) : False := by
  obtain ⟨b, hb⟩ : ∃ b, b = gamma + t ^ 3 / 19 := ⟨_, rfl⟩
  obtain ⟨hbs, hμ⟩ := m_div_le ht ht1 hb
  obtain ⟨hE1, hE2⟩ := mean_norm hu hu' hp hp' hpp hκ
  have hb1 : 1 < b := by linarith [one_lt_gamma, pow_pos ht 3]
  have hb0 : 0 < b := by linarith
  have hw2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt (by positivity)
  have hw1 : 1 ≤ √(1 + t ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg t])
  have hw0 : 0 < √(1 + t ^ 2) := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = t / (2 * √(1 + t ^ 2)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxw : x * √(1 + t ^ 2) = t / 2 := by rw [hx]; field_simp
  have hx1 : x ≤ t / 2 := by rw [← hxw]; exact le_mul_of_one_le_right hx0.le hw1
  have hx2 : x ^ 2 * (1 + t ^ 2) = t ^ 2 / 4 := by
    rw [← hw2, ← mul_pow, hxw]
    ring
  have hloss := loss_le ht ht1 hw0 hw2 hxw hμ (by linarith) (le_sqrt_of_sq_le hE2)
  have ha0 : 0 < (b - C) / b := div_pos (by linarith) hb0
  refine hv.false (x := x) (κ := t ^ 2) (η := (b - C) / b * x / 2) hb0 hbs hu hu'
    hp hp' hpp hκ hx0 (by linarith) (by positivity) fun q hq _ => ?_
  have h1 : (b - C - q * m b) / b = (b - C) / b - q * (m b / b) := by field_simp
  rw [h1, hx2]
  have h2 := mul_nonneg (mul_nonneg hq hx0.le) (sub_nonneg.2 hloss)
  have h3 := mul_nonneg (mul_nonneg ha0.le hx0.le) (sub_nonneg.2 hE1)
  linarith

/-- No value for `C < γ + κ(Y)^(3/2)/19`. -/
theorem IsValue.false_of_lt [Nontrivial Y] {C K : ℝ} {v : Y → ℝ → ℝ} (hv : IsValue C K v)
    (hC : 0 ≤ C) (h : C < gamma + defect Y ^ (3 / 2 : ℝ) / 19) : False := by
  rcases lt_or_ge C gamma with h1 | h1
  · exact hv.false_of_lt_gamma hC h1
  have h2 : 0 ≤ 19 * (C - gamma) := by linarith
  have hd := defect_nonneg (Y := Y)
  have h3 : (19 * (C - gamma)) ^ (2 / 3 : ℝ) < defect Y := by
    have h4 := rpow_lt_rpow h2 (by linarith : 19 * (C - gamma) < defect Y ^ (3 / 2 : ℝ))
      (by norm_num : (0 : ℝ) < 2 / 3)
    rwa [← rpow_mul hd, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, rpow_one] at h4
  obtain ⟨u, u', p, p', κ, hu, hu', hp, hp', hpp, hκ0, hκ1, hκ⟩ := exists_pair (by positivity) h3
  have hκp : 0 < κ := lt_of_le_of_lt (by positivity) hκ0
  have ht : √κ ^ 2 = κ := sq_sqrt hκp.le
  refine hv.false_of_pair (t := √κ) hu hu' hp hp' hpp (sqrt_pos.2 hκp) (sqrt_le_one.2 hκ1)
    (by rw [ht]; exact hκ) ?_
  have h5 : κ ^ (3 / 2 : ℝ) = √κ ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hκp.le]
    norm_num
  have h6 := rpow_lt_rpow (by positivity) hκ0 (by norm_num : (0 : ℝ) < 3 / 2)
  rw [← rpow_mul h2, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, rpow_one, h5] at h6
  linarith

/-- Against every learner, for every `C` below the bound and every `K`, some finite sequence of
losses of norm `1` has regret above `C √T + K`. -/
theorem exists_regret_gt [Nontrivial Y] {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) {C : ℝ}
    (h : C < gamma + defect Y ^ (3 / 2 : ℝ) / 19) (K : ℝ) :
    ∃ (T : ℕ) (g : ℕ → Y), (∀ t, ‖g t‖ = 1) ∧
      C * √T + K < paid F g T + ‖∑ t ∈ range T, g t‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he⟩ := exists_norm_eq Y (zero_le_one (α := ℝ))
  have hpos : 0 < gamma + defect Y ^ (3 / 2 : ℝ) / 19 := by
    have := gamma_pos
    have := rpow_nonneg (defect_nonneg (Y := Y)) (3 / 2 : ℝ)
    linarith
  refine (isValue_value (C := max C 0) (K := K) fun W a hW ha => ?_).false_of_lt
    (le_max_right _ _) (max_lt h hpos)
  obtain ⟨T, g, hg, h1⟩ := ha.exists_losses he F hF
  have h2 := hcon T g hg
  rw [zero_add] at h1
  have h3 : C * √(T : ℝ) ≤ max C 0 * √(T : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)
  have h4 : max C 0 * √(T : ℝ) ≤ max C 0 * √(W + T) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (le_max_right _ _)
  linarith

end UnknownHorizon
