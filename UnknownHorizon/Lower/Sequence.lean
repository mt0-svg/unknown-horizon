/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Lower.Gain
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# One infinite sequence

A finite sequence of losses extends to a longer one whose regret is above `C √T`, for every `C` below
the bound (`exists_extension`): the first `n` rounds cost at most `2 n`, which `exists_regret_gt`
absorbs in its constant `K`. Repeated with `C` increasing to the bound, this gives one infinite sequence
whose regret divided by `√T` has a limsup at least the bound (`exists_limsup_ge`).
-/

open Real Finset Filter

namespace UnknownHorizon

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The regret at `T`. -/
noncomputable def total (F : ℕ → (ℕ → Y) → Y → ℝ) (g : ℕ → Y) (T : ℕ) : ℝ :=
  paid F g T + ‖∑ t ∈ range T, g t‖

omit [NormedSpace ℝ Y] in
theorem total_congr {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) {g g' : ℕ → Y} {T : ℕ}
    (h : ∀ i < T, g i = g' i) : total F g T = total F g' T := by
  unfold total paid
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [hF.past t g g' fun i hi => h i (hi.trans ht), h t ht]
  · rw [sum_congr rfl fun t ht => h t (mem_range.1 ht)]

omit [NormedSpace ℝ Y] in
theorem abs_paid_le {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) {g : ℕ → Y} (hg : ∀ t, ‖g t‖ = 1)
    (n : ℕ) : |paid F g n| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun t _ => hF.le_one t g (g t) (hg t)).trans ?_
  simp

theorem exists_extension [Nontrivial Y] {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) {C : ℝ}
    (hC : 0 ≤ C) (h : C < gamma + defect Y ^ (3 / 2 : ℝ) / 19) (n : ℕ) {g : ℕ → Y}
    (hg : ∀ t, ‖g t‖ = 1) :
    ∃ (n' : ℕ) (g' : ℕ → Y), n < n' ∧ (∀ t, ‖g' t‖ = 1) ∧ (∀ i < n, g' i = g i) ∧
      C * √n' < total F g' n' := by
  obtain ⟨T, g', hg', h1⟩ := exists_regret_gt (hF.shift n g) h (2 * n + C * √n)
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · have : 0 ≤ C * √(n : ℝ) := by positivity
      simp [paid] at h1
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · exact hT
  refine ⟨n + T, splice n g g', by omega, norm_splice hg hg', fun i hi => by simp [splice, hi], ?_⟩
  rw [total, paid_splice hF, sum_splice]
  have h2 := (abs_le.1 (abs_paid_le hF hg n)).1
  have h3 : ‖∑ t ∈ range n, g t‖ ≤ n := by
    refine (norm_sum_le _ _).trans ?_
    simp [hg]
  have h4 : ‖∑ t ∈ range T, g' t‖
      ≤ ‖∑ t ∈ range n, g t + ∑ t ∈ range T, g' t‖ + ‖∑ t ∈ range n, g t‖ := by
    have := norm_sub_le (∑ t ∈ range n, g t + ∑ t ∈ range T, g' t) (∑ t ∈ range n, g t)
    rwa [add_sub_cancel_left] at this
  have h5 : C * √((n + T : ℕ) : ℝ) ≤ C * √n + C * √T := by
    rw [← mul_add, Nat.cast_add]
    refine mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨by positivity, ?_⟩) hC
    rw [add_sq, sq_sqrt (Nat.cast_nonneg n), sq_sqrt (Nat.cast_nonneg T)]
    linarith [mul_nonneg (sqrt_nonneg (n : ℝ)) (sqrt_nonneg (T : ℝ))]
  linarith

/-- One infinite sequence for all the constants below the bound. -/
theorem exists_sequence [Nontrivial Y] {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) :
    ∃ g : ℕ → Y, (∀ t, ‖g t‖ = 1) ∧ ∀ C, C < gamma + defect Y ^ (3 / 2 : ℝ) / 19 →
      ∃ᶠ T : ℕ in atTop, C * √T < total F g T := by
  set B := gamma + defect Y ^ (3 / 2 : ℝ) / 19 with hB
  have hB0 : 0 < B := by
    have := gamma_pos
    have := rpow_nonneg (defect_nonneg (Y := Y)) (3 / 2 : ℝ)
    linarith
  obtain ⟨e, he⟩ := exists_norm_eq Y (zero_le_one (α := ℝ))
  -- the constants
  set c' : ℕ → ℝ := fun j => max (B - 1 / ((j : ℝ) + 1)) 0 with hc'
  have hcB : ∀ j, c' j < B := fun j => max_lt (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := j)]) hB0
  have hc0 : ∀ j, 0 ≤ c' j := fun j => le_max_right _ _
  -- the extensions
  have ext : ∀ (j : ℕ) (s : {s : ℕ × (ℕ → Y) // ∀ t, ‖s.2 t‖ = 1}),
      ∃ s' : {s : ℕ × (ℕ → Y) // ∀ t, ‖s.2 t‖ = 1}, s.1.1 < s'.1.1 ∧
        (∀ i < s.1.1, s'.1.2 i = s.1.2 i) ∧ c' j * √s'.1.1 < total F s'.1.2 s'.1.1 := by
    rintro j ⟨⟨n, g⟩, hg⟩
    obtain ⟨n', g', h1, h2, h3, h4⟩ := exists_extension hF (hc0 j) (hcB j) n hg
    exact ⟨⟨⟨n', g'⟩, h2⟩, h1, h3, h4⟩
  choose next hn1 hn2 hn3 using ext
  let s : ℕ → {s : ℕ × (ℕ → Y) // ∀ t, ‖s.2 t‖ = 1} :=
    fun j => Nat.rec ⟨⟨0, fun _ => e⟩, fun _ => he⟩ next j
  have hs : ∀ j, s (j + 1) = next j (s j) := fun j => rfl
  have hmono : StrictMono fun j => (s j).1.1 :=
    strictMono_nat_of_lt_succ fun j => by rw [hs]; exact hn1 j (s j)
  have hle : ∀ j, j ≤ (s j).1.1 := fun j => hmono.le_apply
  have stable : ∀ j k, j ≤ k → ∀ i < (s j).1.1, (s k).1.2 i = (s j).1.2 i := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun i _ => rfl
    | succ k hjk ih =>
      intro i hi
      rw [hs, hn2 k (s k) i (hi.trans_le (hmono.monotone hjk)), ih i hi]
  refine ⟨fun i => (s (i + 1)).1.2 i, fun i => (s (i + 1)).2 i, fun C hC => ?_⟩
  have agree : ∀ j, ∀ i < (s j).1.1, (s (i + 1)).1.2 i = (s j).1.2 i := by
    intro j i hi
    rcases le_total (i + 1) j with h | h
    · exact (stable _ _ h i ((Nat.lt_succ_self i).trans_le (hle (i + 1)))).symm
    · exact stable _ _ h i hi
  rw [frequently_atTop]
  intro T₀
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hC)
  set j := max T₀ k with hj
  refine ⟨(s (j + 1)).1.1, ((le_max_left T₀ k).trans (Nat.le_succ j)).trans (hle (j + 1)), ?_⟩
  rw [total_congr hF (agree (j + 1))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) (hn3 j (s j))
  refine le_trans ?_ (le_max_left _ _)
  have : 1 / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := Nat.one_div_le_one_div (le_max_right T₀ k)
  linarith

/-- The lower bound for every causal learner. -/
theorem exists_limsup_ge [Nontrivial Y] {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) :
    ∃ g : ℕ → Y, (∀ t, ‖g t‖ = 1) ∧ ((gamma + defect Y ^ (3 / 2 : ℝ) / 19 : ℝ) : EReal) ≤
      limsup (fun T : ℕ => ((total F g T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨g, hg, h⟩ := exists_sequence hF
  refine ⟨g, hg, le_of_forall_lt fun z hz => ?_⟩
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  refine hr1.trans_le (le_limsup_of_frequently_le ?_)
  refine ((h r (EReal.coe_lt_coe_iff.1 hr2)).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro T ⟨h1, h2⟩
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (sqrt_pos.2 (by exact_mod_cast h2))]
  exact h1.le

end UnknownHorizon
