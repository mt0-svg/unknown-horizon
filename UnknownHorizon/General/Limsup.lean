/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Learner
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

/-!
# One infinite sequence against one learner

If no constant below `B`, a number or `∞`, bounds the trees, then every learner has one infinite sequence of losses with
`N(g_t) = 1` whose regret divided by `√T` has a limsup at least `B` (`exists_limsup_of_noBound`). A finite sequence that
beats `C √T + M` for every `M` is put after any finite past, whose cost `M` absorbs, with constants `C` increasing to `B`.
-/

open Real Finset Filter

namespace UnknownHorizon

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {H N : G → ℝ}

/-- What a learner pays, plus the gain of the sum of the losses. -/
noncomputable def totalOf (H : G → ℝ) (F : ℕ → (ℕ → G) → G → ℝ) (g : ℕ → G) (T : ℕ) : ℝ :=
  paid F g T + H (∑ t ∈ range T, g t)

omit [Module ℝ G] in
theorem totalOf_congr {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F) {g g' : ℕ → G} {T : ℕ}
    (h : ∀ i < T, g i = g' i) : totalOf H F g T = totalOf H F g' T := by
  unfold totalOf paid
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [hF.past t g g' fun i hi => h i (hi.trans ht), h t ht]
  · rw [sum_congr rfl fun t ht => h t (mem_range.1 ht)]

/-- A constant that does not bound the trees is beaten by any margin, by finitely many losses. -/
theorem exists_total_gt (hG : Gain H N) {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F) {C : ℝ} (hC : 0 ≤ C)
    (h : ¬ TreeBound H N C) (M : ℝ) :
    ∃ (T : ℕ) (g : ℕ → G), (∀ t, N (g t) = 1) ∧ C * √T + M < totalOf H F g T := by
  by_contra hcon
  push Not at hcon
  exact h (treeBound_of_learner hG hF hC fun g hg T => hcon T g hg)

/-- The first `n` rounds cost at most `2 n`. -/
theorem neg_two_mul_le (hG : Gain H N) {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F) {g : ℕ → G}
    (hg : ∀ t, N (g t) = 1) (n : ℕ) : -(2 * (n : ℝ)) ≤ paid F g n - H (-∑ t ∈ range n, g t) := by
  induction n with
  | zero => simp [paid, hG.zero]
  | succ n ih =>
    have h1 := hF.low n g (g n)
    have h2 := hG.pair (g n)
    have h3 := hG.add_le (-∑ t ∈ range n, g t) (-g n)
    rw [hg] at h2
    rw [paid, sum_range_succ, sum_range_succ, neg_add, ← paid]
    push_cast
    linarith

theorem exists_extension' (hG : Gain H N) {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F) {C : ℝ} (hC : 0 ≤ C)
    (h : ¬ TreeBound H N C) (n : ℕ) {g : ℕ → G} (hg : ∀ t, N (g t) = 1) :
    ∃ (n' : ℕ) (g' : ℕ → G), n < n' ∧ (∀ t, N (g' t) = 1) ∧ (∀ i < n, g' i = g i) ∧
      C * √n' < totalOf H F g' n' := by
  obtain ⟨T, g', hg', h1⟩ := exists_total_gt hG (hF.shift n g) hC h (2 * n + C * √n)
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · have : 0 ≤ C * √(n : ℝ) := by positivity
      simp [totalOf, paid, hG.zero] at h1
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · exact hT
  refine ⟨n + T, splice n g g', by omega, unit_splice hg hg', fun i hi => by simp [splice, hi], ?_⟩
  rw [totalOf] at h1
  rw [totalOf, hF.paid_splice, sum_splice']
  have h2 := neg_two_mul_le hG hF hg n
  have h4 := hG.add_le (∑ t ∈ range n, g t + ∑ t ∈ range T, g' t) (-∑ t ∈ range n, g t)
  rw [add_neg_cancel_comm] at h4
  have h5 : C * √((n + T : ℕ) : ℝ) ≤ C * √n + C * √T := by
    rw [← mul_add, Nat.cast_add]
    refine mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨by positivity, ?_⟩) hC
    rw [add_sq, sq_sqrt (Nat.cast_nonneg n), sq_sqrt (Nat.cast_nonneg T)]
    linarith [mul_nonneg (sqrt_nonneg (n : ℝ)) (sqrt_nonneg (T : ℝ))]
  linarith

/-- One infinite sequence for a sequence of constants, each beaten later and later. -/
theorem exists_sequence_seq (hG : Gain H N) {e : G} (he : N e = 1) {F : ℕ → (ℕ → G) → G → ℝ}
    (hF : GenLearner H F) {u : ℕ → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu : ∀ j, ¬ TreeBound H N (u j)) :
    ∃ g : ℕ → G, (∀ t, N (g t) = 1) ∧ ∀ j, ∃ T : ℕ, j < T ∧ u j * √T < totalOf H F g T := by
  have ext : ∀ (j : ℕ) (s : {s : ℕ × (ℕ → G) // ∀ t, N (s.2 t) = 1}),
      ∃ s' : {s : ℕ × (ℕ → G) // ∀ t, N (s.2 t) = 1}, s.1.1 < s'.1.1 ∧
        (∀ i < s.1.1, s'.1.2 i = s.1.2 i) ∧ u j * √s'.1.1 < totalOf H F s'.1.2 s'.1.1 := by
    rintro j ⟨⟨n, g⟩, hg⟩
    obtain ⟨n', g', h1, h2, h3, h4⟩ := exists_extension' hG hF (hu0 j) (hu j) n hg
    exact ⟨⟨⟨n', g'⟩, h2⟩, h1, h3, h4⟩
  choose next hn1 hn2 hn3 using ext
  let s : ℕ → {s : ℕ × (ℕ → G) // ∀ t, N (s.2 t) = 1} :=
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
  have agree : ∀ j, ∀ i < (s j).1.1, (s (i + 1)).1.2 i = (s j).1.2 i := by
    intro j i hi
    rcases le_total (i + 1) j with h | h
    · exact (stable _ _ h i ((Nat.lt_succ_self i).trans_le (hle (i + 1)))).symm
    · exact stable _ _ h i hi
  refine ⟨fun i => (s (i + 1)).1.2 i, fun i => (s (i + 1)).2 i, fun j => ⟨(s (j + 1)).1.1, hle (j + 1), ?_⟩⟩
  rw [totalOf_congr hF (agree (j + 1))]
  exact hn3 j (s j)

/-- **One infinite sequence.** -/
theorem exists_limsup (hG : Gain H N) {e : G} (he : N e = 1) {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F)
    {b : EReal} (hb : 0 < b) (h : ∀ C : ℝ, 0 ≤ C → (C : EReal) < b → ¬ TreeBound H N C) :
    ∃ g : ℕ → G, (∀ t, N (g t) = 1) ∧
      b ≤ limsup (fun T : ℕ => ((totalOf H F g T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨v, -, hv, hlim⟩ := exists_seq_strictMono_tendsto' hb
  have hreal : ∀ j, ((v j).toReal : EReal) = v j := fun j =>
    EReal.coe_toReal ((hv j).2.trans_le le_top).ne (bot_le.trans_lt (EReal.bot_lt_zero.trans (hv j).1)).ne'
  have hv0 : ∀ j, 0 ≤ (v j).toReal := fun j => EReal.toReal_nonneg (hv j).1.le
  obtain ⟨g, hg, h1⟩ := exists_sequence_seq hG he hF hv0 fun j => h _ (hv0 j) (by rw [hreal]; exact (hv j).2)
  refine ⟨g, hg, le_of_forall_lt fun z hz => ?_⟩
  obtain ⟨z', hz1, hz2⟩ := exists_between hz
  refine hz1.trans_le (le_limsup_of_frequently_le ?_)
  rw [frequently_atTop]
  intro T₀
  obtain ⟨j, hj1, hj2⟩ := ((hlim.eventually (lt_mem_nhds hz2)).and (eventually_ge_atTop T₀)).exists
  obtain ⟨T, hT, h2⟩ := h1 j
  refine ⟨T, by omega, hj1.le.trans ?_⟩
  have hT0 : (0 : ℝ) < √T := sqrt_pos.2 (by exact_mod_cast (Nat.zero_le j).trans_lt hT)
  rw [← hreal j, EReal.coe_le_coe_iff, le_div_iff₀ hT0]
  exact h2.le

/-- **One infinite sequence**, with no loss of size `1` given: the hypothesis at `C = 0` provides one. -/
theorem exists_limsup_of_noBound (hG : Gain H N) {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F)
    {b : EReal} (hb : 0 < b) (h : ∀ C : ℝ, 0 ≤ C → (C : EReal) < b → ¬ TreeBound H N C) :
    ∃ g : ℕ → G, (∀ t, N (g t) = 1) ∧
      b ≤ limsup (fun T : ℕ => ((totalOf H F g T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨y, hy⟩ : ∃ y, N y ≠ 0 := by
    by_contra h0
    push Not at h0
    exact h 0 le_rfl (by simpa using hb) (treeBound_of_zero hG h0)
  obtain ⟨e, he⟩ := hG.exists_unit hy
  exact exists_limsup hG he hF hb h

end UnknownHorizon
