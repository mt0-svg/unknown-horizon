/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Lower.Sequence

@[expose] public section

/-!
# One infinite sequence, for any gain and any bound

The construction of `UnknownHorizon.Lower.Sequence`, without its bound: `exists_sequence_of` asks only
that a quantity `G g T`, a function of the first `T` losses, can always be brought above `C √T` later
by changing the losses to come. `extension_of` gives this for a causal learner and a gain `H` at the
end that is Lipschitz, from finite sequences.
-/

open Real Finset Filter

namespace UnknownHorizon

variable {Y : Type*}

/-- One infinite sequence for all the constants below `B`. `E` is the set of losses allowed. -/
theorem exists_sequence_of {E : Set Y} (hE : E.Nonempty) {G : (ℕ → Y) → ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hG : ∀ g g' : ℕ → Y, ∀ T : ℕ, (∀ i < T, g i = g' i) → G g T = G g' T)
    (hext : ∀ C : ℝ, 0 ≤ C → C < B → ∀ (n : ℕ) (g : ℕ → Y), (∀ t, g t ∈ E) →
      ∃ (n' : ℕ) (g' : ℕ → Y), n < n' ∧ (∀ t, g' t ∈ E) ∧ (∀ i < n, g' i = g i) ∧
        C * √n' < G g' n') :
    ∃ g : ℕ → Y, (∀ t, g t ∈ E) ∧ ∀ C, C < B → ∃ᶠ T : ℕ in atTop, C * √T < G g T := by
  obtain ⟨e, he⟩ := hE
  set c' : ℕ → ℝ := fun j => max (B - 1 / ((j : ℝ) + 1)) 0 with hc'
  have hcB : ∀ j, c' j < B := fun j =>
    max_lt (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := j)]) hB
  have hc0 : ∀ j, 0 ≤ c' j := fun j => le_max_right _ _
  have ext : ∀ (j : ℕ) (s : {s : ℕ × (ℕ → Y) // ∀ t, s.2 t ∈ E}),
      ∃ s' : {s : ℕ × (ℕ → Y) // ∀ t, s.2 t ∈ E}, s.1.1 < s'.1.1 ∧
        (∀ i < s.1.1, s'.1.2 i = s.1.2 i) ∧ c' j * √s'.1.1 < G s'.1.2 s'.1.1 := by
    rintro j ⟨⟨n, g⟩, hg⟩
    obtain ⟨n', g', h1, h2, h3, h4⟩ := hext _ (hc0 j) (hcB j) n g hg
    exact ⟨⟨⟨n', g'⟩, h2⟩, h1, h3, h4⟩
  choose next hn1 hn2 hn3 using ext
  let s : ℕ → {s : ℕ × (ℕ → Y) // ∀ t, s.2 t ∈ E} :=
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
  rw [hG _ _ _ (agree (j + 1))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) (hn3 j (s j))
  refine le_trans ?_ (le_max_left _ _)
  have : 1 / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := Nat.one_div_le_one_div (le_max_right T₀ k)
  linarith

/-- The frequent form of the bound gives the limsup. -/
theorem le_limsup_div_sqrt {a : ℕ → ℝ} {B : ℝ}
    (h : ∀ C, C < B → ∃ᶠ T : ℕ in atTop, C * √T < a T) :
    (B : EReal) ≤ limsup (fun T : ℕ => ((a T / √T : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt fun z hz => ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  refine hr1.trans_le (le_limsup_of_frequently_le ?_)
  refine ((h r (EReal.coe_lt_coe_iff.1 hr2)).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro T ⟨h1, h2⟩
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (sqrt_pos.2 (by exact_mod_cast h2))]
  exact h1.le

variable [NormedAddCommGroup Y]

/-- What a causal learner pays, plus a gain `H` of the sum of the losses. -/
noncomputable def gain (F : ℕ → (ℕ → Y) → Y → ℝ) (H : Y → ℝ) (g : ℕ → Y) (T : ℕ) : ℝ :=
  paid F g T + H (∑ t ∈ range T, g t)

theorem gain_congr {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) (H : Y → ℝ) (g g' : ℕ → Y) (T : ℕ)
    (h : ∀ i < T, g i = g' i) : gain F H g T = gain F H g' T := by
  unfold gain paid
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [hF.past t g g' fun i hi => h i (hi.trans ht), h t ht]
  · rw [sum_congr rfl fun t ht => h t (mem_range.1 ht)]

/-- Finite sequences with a large gain against every causal learner extend any beginning. `H` is
Lipschitz with a constant `L`. -/
theorem extension_of {H : Y → ℝ} {L B : ℝ} (hL : 0 ≤ L) (hH0 : H 0 ≤ 0)
    (hH : ∀ s s' : Y, H s' ≤ H (s + s') + L * ‖s‖)
    (hfin : ∀ F : ℕ → (ℕ → Y) → Y → ℝ, Causal F → ∀ C : ℝ, C < B → ∀ K : ℝ,
      ∃ (T : ℕ) (g : ℕ → Y), (∀ t, ‖g t‖ = 1) ∧ C * √T + K < gain F H g T)
    {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) {C : ℝ} (hC : 0 ≤ C) (h : C < B) (n : ℕ) (g : ℕ → Y)
    (hg : ∀ t, ‖g t‖ = 1) :
    ∃ (n' : ℕ) (g' : ℕ → Y), n < n' ∧ (∀ t, ‖g' t‖ = 1) ∧ (∀ i < n, g' i = g i) ∧
      C * √n' < gain F H g' n' := by
  obtain ⟨T, g', hg', h1⟩ := hfin _ (hF.shift n g) C h ((1 + L) * n + C * √n)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK : 0 ≤ (1 + L) * n + C * √(n : ℝ) := by positivity
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp only [gain, paid, range_zero, sum_empty, Nat.cast_zero, sqrt_zero, mul_zero] at h1
      linarith
    · exact hT
  refine ⟨n + T, splice n g g', by omega, norm_splice hg hg', fun i hi => by simp [splice, hi], ?_⟩
  rw [gain] at h1
  rw [gain, paid_splice hF, sum_splice]
  have h2 := (abs_le.1 (abs_paid_le hF hg n)).1
  have h3 : ‖∑ t ∈ range n, g t‖ ≤ n := by
    refine (norm_sum_le _ _).trans ?_
    simp [hg]
  have h4 := hH (∑ t ∈ range n, g t) (∑ t ∈ range T, g' t)
  have h6 := mul_le_mul_of_nonneg_left h3 hL
  have h5 : C * √((n + T : ℕ) : ℝ) ≤ C * √n + C * √T := by
    rw [← mul_add, Nat.cast_add]
    refine mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨by positivity, ?_⟩) hC
    rw [add_sq, sq_sqrt (Nat.cast_nonneg n), sq_sqrt (Nat.cast_nonneg T)]
    linarith [mul_nonneg (sqrt_nonneg (n : ℝ)) (sqrt_nonneg (T : ℝ))]
  linarith

end UnknownHorizon
