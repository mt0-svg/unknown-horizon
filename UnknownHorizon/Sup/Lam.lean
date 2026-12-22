/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.DefsSup
public import UnknownHorizon.Kummer

@[expose] public section

/-!
# The constants `λ(a)`, positive roots of `m = a`
-/

open Real Finset

namespace UnknownHorizon

theorem exists_m_eq {a : ℝ} (ha : -1 < a) : ∃ y : ℝ, 0 < y ∧ m y = a := by
  have h2 : a ≤ m (a + 2) := by
    refine le_trans ?_ (neg_one_add_le_m _)
    nlinarith [sq_nonneg (a + 1)]
  obtain ⟨y, ⟨h1, _⟩, h3⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ a + 2)
    continuous_m.continuousOn ⟨by rw [m_zero]; exact ha.le, h2⟩
  refine ⟨y, lt_of_le_of_ne h1 fun h => ?_, h3⟩
  rw [← h, m_zero] at h3
  exact ha.ne h3

theorem lam_mem {a : ℝ} (ha : -1 < a) : 0 < lam a ∧ m (lam a) = a := by
  obtain ⟨y, hy, hm⟩ := exists_m_eq ha
  have hset : {z : ℝ | 0 < z ∧ z * expInt z - exp (z ^ 2 / 2) = a} = {y} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hz'⟩
      exact strictMonoOn_m.injOn (Set.mem_Ici.2 hz.le) (Set.mem_Ici.2 hy.le) (hz'.trans hm.symm)
    · rintro rfl
      exact ⟨hy, hm⟩
  have : lam a = y := by rw [lam, hset, csInf_singleton]
  rw [this]
  exact ⟨hy, hm⟩

theorem lam_pos {a : ℝ} (ha : -1 < a) : 0 < lam a := (lam_mem ha).1

theorem m_lam {a : ℝ} (ha : -1 < a) : m (lam a) = a := (lam_mem ha).2

/-- For `a > -1`, `λ(a)` is positive, and it is the only positive root of its equation. -/
theorem lam_unique {a : ℝ} (ha : -1 < a) :
    0 < lam a ∧ ∀ y : ℝ, 0 < y → (y * expInt y - exp (y ^ 2 / 2) = a ↔ y = lam a) := by
  refine ⟨lam_pos ha, fun y hy => ⟨fun h => ?_, ?_⟩⟩
  · exact strictMonoOn_m.injOn (Set.mem_Ici.2 hy.le) (Set.mem_Ici.2 (lam_pos ha).le)
      (h.trans (m_lam ha).symm)
  · rintro rfl
    exact m_lam ha

theorem lt_lam_iff {a y : ℝ} (ha : -1 < a) (hy : 0 ≤ y) : y < lam a ↔ m y < a := by
  conv_rhs => rw [← m_lam ha]
  exact (strictMonoOn_m.lt_iff_lt (Set.mem_Ici.2 hy) (Set.mem_Ici.2 (lam_pos ha).le)).symm

theorem lam_lt_iff {a y : ℝ} (ha : -1 < a) (hy : 0 ≤ y) : lam a < y ↔ a < m y := by
  conv_rhs => rw [← m_lam ha]
  exact (strictMonoOn_m.lt_iff_lt (Set.mem_Ici.2 (lam_pos ha).le) (Set.mem_Ici.2 hy)).symm

/-- `λ(0) = γ`. -/
theorem lam_zero : lam 0 = gamma :=
  strictMonoOn_m.injOn (Set.mem_Ici.2 (lam_pos (by norm_num)).le) (Set.mem_Ici.2 gamma_pos.le)
    ((m_lam (by norm_num)).trans m_gamma.symm)

/-- Upper bound of `m` by a partial sum and what is left of the exponential. -/
theorem m_le_partial_exp (y : ℝ) (N : ℕ) :
    m y ≤ -1 + ∑ n ∈ range N, (y ^ 2 / 2) ^ (n + 1) / ((n + 1).factorial * (2 * n + 1))
      + (exp (y ^ 2 / 2) - ∑ n ∈ range (N + 1), (y ^ 2 / 2) ^ n / n.factorial) := by
  have h1 := (hasSum_nat_add_iff' N).2 (hasSum_m y)
  have h2 := (hasSum_nat_add_iff' (N + 1)).2 (hasSum_exp (y ^ 2 / 2))
  have h3 := hasSum_le (fun n => ?_) h1 h2
  · linarith
  · rw [show n + (N + 1) = n + N + 1 by ring]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    refine le_mul_of_one_le_right (by positivity) ?_
    have : (0 : ℝ) ≤ (n + N : ℕ) := Nat.cast_nonneg _
    linarith

/-- The first decimals of `λ(1)`. -/
theorem lam_one_bounds : 1.72368 < lam 1 ∧ lam 1 < 1.72370 := by
  constructor
  · rw [lt_lam_iff (by norm_num) (by norm_num)]
    have h1 : exp ((1.72368 : ℝ) ^ 2 / 2) = exp ((1.72368 : ℝ) ^ 2 / 4) ^ 2 := by
      rw [← exp_nat_mul]; norm_num
    have h2 := exp_bound' (x := (1.72368 : ℝ) ^ 2 / 4) (by positivity) (by norm_num)
      (n := 10) (by norm_num)
    have h3 := pow_le_pow_left₀ (exp_pos _).le h2 2
    rw [← h1] at h3
    refine (m_le_partial_exp _ 12).trans_lt ?_
    refine lt_of_le_of_lt (add_le_add_right (sub_le_sub_right h3 _) _) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · rw [lam_lt_iff (by norm_num) (by norm_num)]
    refine lt_of_lt_of_le ?_ (partial_le_m _ 12)
    norm_num [sum_range_succ, Nat.factorial]

theorem lam_one_pos : 0 < lam 1 := lam_pos (by norm_num)

theorem lam_one_lt_two : lam 1 < 2 := by linarith [lam_one_bounds.2]

/-- `m` on the square `|y₁| + |y₂| ≤ r` is largest at the vertices. -/
theorem m_add_le {y₁ y₂ r : ℝ} (hr : 0 < r) (h : |y₁| + |y₂| ≤ r) : m y₁ + m y₂ ≤ m r - 1 := by
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ r → m a ≤ a / r * (m r + 1) - 1 := fun a ha har => by
    have h1 := convexOn_m.2 (Set.mem_univ 0) (Set.mem_univ r)
      (sub_nonneg.2 ((div_le_one hr).2 har)) (div_nonneg ha hr.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, m_zero, div_mul_cancel₀ _ hr.ne'] at h1
    linarith
  have h0 : 0 ≤ m r + 1 := by nlinarith [neg_one_add_le_m r]
  have h1 := key _ (abs_nonneg y₁) (by linarith [abs_nonneg y₂])
  have h2 := key _ (abs_nonneg y₂) (by linarith [abs_nonneg y₁])
  rw [m_abs] at h1 h2
  have h3 : (|y₁| / r + |y₂| / r) * (m r + 1) ≤ 1 * (m r + 1) := by
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [← add_div, div_le_one hr]
    exact h
  linarith

end UnknownHorizon
