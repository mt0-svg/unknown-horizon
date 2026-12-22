/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The game as a value function on finite trees

The lower bounds use no probability. `Win C S W a` says that an adversary who stands at the point `S`
with the clock at `W` can, by a finite tree of moves `± e` with `‖e‖ = 1`, make the mean over the two
signs of `‖S‖ - C √W` at the leaves equal to `a`. Against a learner whose regret is at most
`C √T + K`, every such `a` at `S = 0` is at most `K` (`Win.exists_losses`), so the supremum `value` is
finite; it is `1`-Lipschitz in `S`, above `‖S‖ - C √W`, and above the mean of its values after `± e`.

`comparison` is the maximum principle that replaces optional stopping at unbounded times: a function
`φ` below its mean on a domain and below `f` at its exits is below `f`, as soon as a nonnegative
`ψ`, above its mean, grows faster than `φ - f`.
-/

open Real Finset

namespace UnknownHorizon

/-! ## Comparison -/

/-- Comparison on the walk `j ↦ j ± 1` in the domain `D`, `R` being an invariant of the walk. -/
theorem comparison {f φ ψ : ℤ → ℕ → ℝ} {D R : ℤ → ℕ → Prop}
    (hR : ∀ j n, R j n → D j n → R (j + 1) (n + 1) ∧ R (j - 1) (n + 1))
    (hf : ∀ j n, R j n → D j n → (f (j + 1) (n + 1) + f (j - 1) (n + 1)) / 2 ≤ f j n)
    (hφ : ∀ j n, R j n → D j n → φ j n ≤ (φ (j + 1) (n + 1) + φ (j - 1) (n + 1)) / 2)
    (hψ : ∀ j n, R j n → D j n → (ψ (j + 1) (n + 1) + ψ (j - 1) (n + 1)) / 2 ≤ ψ j n)
    (hb : ∀ j n, R j n → ¬ D j n → φ j n ≤ f j n ∧ 0 ≤ ψ j n)
    (hg : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ j n, N ≤ n → R j n → D j n → φ j n - η * ψ j n ≤ f j n)
    {j : ℤ} {n : ℕ} (h : R j n) : φ j n ≤ f j n := by
  have key : ∀ η : ℝ, 0 < η → φ j n - η * ψ j n ≤ f j n := by
    intro η hη
    obtain ⟨N, hN⟩ := hg η hη
    have exit : ∀ j n, R j n → ¬ D j n → φ j n - η * ψ j n ≤ f j n := fun j n hr hd => by
      obtain ⟨h1, h2⟩ := hb j n hr hd
      linarith [mul_nonneg hη.le h2]
    have main : ∀ k : ℕ, ∀ j n, R j n → N ≤ n + k → φ j n - η * ψ j n ≤ f j n := by
      intro k
      induction k with
      | zero =>
        intro j n hr hn
        by_cases hd : D j n
        · exact hN j n hn hr hd
        · exact exit j n hr hd
      | succ k ih =>
        intro j n hr hn
        by_cases hd : D j n
        · obtain ⟨r1, r2⟩ := hR j n hr hd
          have i1 := ih _ _ r1 (by omega)
          have i2 := ih _ _ r2 (by omega)
          have h1 := hf j n hr hd
          have h2 := hφ j n hr hd
          have h3 := mul_le_mul_of_nonneg_left (hψ j n hr hd) hη.le
          linarith
        · exact exit j n hr hd
    exact main N j n h (by omega)
  by_contra hlt
  push Not at hlt
  rcases le_or_gt (ψ j n) 0 with h0 | h0
  · linarith [key 1 one_pos]
  · have h1 := key ((φ j n - f j n) / (2 * ψ j n)) (div_pos (by linarith) (by linarith))
    have h2 : (φ j n - f j n) / (2 * ψ j n) * ψ j n = (φ j n - f j n) / 2 := by
      field_simp
    linarith

/-- `A + B √(W + n)` is below `η n` for large `n`. -/
theorem exists_sqrt_le (A B : ℝ) {W η : ℝ} (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A + B * √(W + n) ≤ η * n := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((A + B ^ 2 / (2 * η) + η * W / 2) * (2 / η))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : √(W + n) ^ 2 = W + n := sq_sqrt (by positivity)
  have h2 : B * √(W + n) ≤ B ^ 2 / (2 * η) + η * (W + n) / 2 := by
    have h3 : B ^ 2 / (2 * η) + η * √(W + n) ^ 2 / 2 - B * √(W + n)
        = (B - η * √(W + n)) ^ 2 / (2 * η) := by
      field_simp
      ring
    have h4 : 0 ≤ (B - η * √(W + n)) ^ 2 / (2 * η) := by positivity
    rw [h1] at h3
    linarith
  have h3 : (A + B ^ 2 / (2 * η) + η * W / 2) ≤ n * (η / 2) := by
    have := mul_le_mul_of_nonneg_right (hN.trans hn') (by positivity : 0 ≤ η / 2)
    have h4 : (A + B ^ 2 / (2 * η) + η * W / 2) * (2 / η) * (η / 2)
        = A + B ^ 2 / (2 * η) + η * W / 2 := by field_simp
    linarith
  linarith

/-! ## Finite trees and their value -/

variable {Y : Type*} [NormedAddCommGroup Y]

/-- The adversary at `S`, with the clock at `W`, has a finite tree of moves `± e`, `‖e‖ = 1`, with
mean `a` of `‖S‖ - C √W` at the leaves. -/
inductive Win (C : ℝ) : Y → ℝ → ℝ → Prop
  | stop (S : Y) (W : ℝ) : Win C S W (‖S‖ - C * √W)
  | step {S : Y} {W a a' : ℝ} (e : Y) (he : ‖e‖ = 1) (h : Win C (S + e) (W + 1) a)
      (h' : Win C (S - e) (W + 1) a') : Win C S W ((a + a') / 2)

/-- Translation of a tree. -/
theorem Win.translate {C : ℝ} {S : Y} {W a : ℝ} (h : Win C S W a) :
    ∀ S' : Y, ∃ a', a - ‖S - S'‖ ≤ a' ∧ Win C S' W a' := by
  induction h with
  | stop S W =>
    intro S'
    refine ⟨_, ?_, Win.stop S' W⟩
    linarith [norm_sub_norm_le S S']
  | step e he _ _ ih ih' =>
    intro S'
    obtain ⟨a, h1, h2⟩ := ih (S' + e)
    obtain ⟨a', h1', h2'⟩ := ih' (S' - e)
    refine ⟨_, ?_, Win.step e he h2 h2'⟩
    rw [add_sub_add_right_eq_sub] at h1
    rw [sub_sub_sub_cancel_right] at h1'
    linarith

/-- The value of the game for the adversary. -/
noncomputable def value (C : ℝ) (S : Y) (W : ℝ) : ℝ := sSup {a | Win C S W a}

/-- What the lower bounds use of the value, for clocks `W ≥ 0`. -/
structure IsValue (C K : ℝ) (v : Y → ℝ → ℝ) : Prop where
  low : ∀ S W, 0 ≤ W → ‖S‖ - C * √W ≤ v S W
  lip : ∀ S S' W, 0 ≤ W → v S W ≤ v S' W + ‖S - S'‖
  step : ∀ S W e, 0 ≤ W → ‖e‖ = 1 → (v (S + e) (W + 1) + v (S - e) (W + 1)) / 2 ≤ v S W
  le : ∀ W, 0 ≤ W → v 0 W ≤ K

theorem isValue_value {C K : ℝ} (h : ∀ W a, 0 ≤ W → Win C (0 : Y) W a → a ≤ K) :
    IsValue C K (value C : Y → ℝ → ℝ) := by
  have hbdd : ∀ (S : Y) W, 0 ≤ W → BddAbove {a | Win C S W a} := fun S W hW => by
    refine ⟨K + ‖S‖, fun a ha => ?_⟩
    obtain ⟨a', h1, h2⟩ := Win.translate ha 0
    have := h W a' hW h2
    rw [sub_zero] at h1
    linarith
  have hne : ∀ (S : Y) W, {a | Win C S W a}.Nonempty := fun S W => ⟨_, Win.stop S W⟩
  refine ⟨fun S W hW => le_csSup (hbdd S W hW) (Win.stop S W), fun S S' W hW => ?_,
    fun S W e hW he => ?_, fun W hW => csSup_le (hne 0 W) fun a ha => h W a hW ha⟩
  · refine csSup_le (hne S W) fun a ha => ?_
    obtain ⟨a', h1, h2⟩ := Win.translate ha S'
    have : a' ≤ value C S' W := le_csSup (hbdd S' W hW) h2
    linarith
  · have h1 : value C (S + e) (W + 1) ≤ 2 * value C S W - value C (S - e) (W + 1) := by
      refine csSup_le (hne _ _) fun a ha => ?_
      have h2 : value C (S - e) (W + 1) ≤ 2 * value C S W - a := by
        refine csSup_le (hne _ _) fun a' ha' => ?_
        have : (a + a') / 2 ≤ value C S W := le_csSup (hbdd S W hW) (Win.step e he ha ha')
        linarith
      linarith
    linarith

/-! ## Trees against a learner -/

/-- `g` for the first `n` rounds, then `g'`. -/
def splice (n : ℕ) (g g' : ℕ → Y) : ℕ → Y := fun i => if i < n then g i else g' (i - n)

/-- A learner seen from the losses: `F t g y` is the loss paid at round `t` when the losses are `g`
and the loss of the round is `y`. It depends on the past only, is odd in `y` and is at most `1` on
the unit sphere. -/
structure Causal (F : ℕ → (ℕ → Y) → Y → ℝ) : Prop where
  past : ∀ t g g', (∀ i < t, g i = g' i) → F t g = F t g'
  odd : ∀ t g y, F t g (-y) = -F t g y
  le_one : ∀ t g y, ‖y‖ = 1 → |F t g y| ≤ 1

/-- The learner after `n` rounds of losses `g`. -/
def shift (F : ℕ → (ℕ → Y) → Y → ℝ) (n : ℕ) (g : ℕ → Y) : ℕ → (ℕ → Y) → Y → ℝ :=
  fun t g' => F (n + t) (splice n g g')

/-- What the learner pays in the first `T` rounds. -/
def paid (F : ℕ → (ℕ → Y) → Y → ℝ) (g : ℕ → Y) (T : ℕ) : ℝ := ∑ t ∈ range T, F t g (g t)

theorem Causal.shift {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) (n : ℕ) (g : ℕ → Y) :
    Causal (shift F n g) where
  past t g₁ g₂ h := hF.past _ _ _ fun i hi => by
    unfold splice
    split_ifs with h1
    · rfl
    · exact h _ (by omega)
  odd _ _ _ := hF.odd _ _ _
  le_one _ _ _ := hF.le_one _ _ _

theorem paid_splice {F : ℕ → (ℕ → Y) → Y → ℝ} (hF : Causal F) (n T : ℕ) (g g' : ℕ → Y) :
    paid F (splice n g g') (n + T) = paid F g n + paid (shift F n g) g' T := by
  unfold paid
  rw [sum_range_add]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [hF.past t (splice n g g') g fun i hi => by simp [splice, hi.trans ht]]
    simp [splice, ht]
  · exact sum_congr rfl fun t _ => by simp [shift, splice]

theorem sum_splice (n T : ℕ) (g g' : ℕ → Y) :
    ∑ t ∈ range (n + T), splice n g g' t = ∑ t ∈ range n, g t + ∑ t ∈ range T, g' t := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun t ht => by simp [splice, mem_range.1 ht]
  · exact sum_congr rfl fun t _ => by simp [splice]

theorem norm_splice {n : ℕ} {g g' : ℕ → Y} (hg : ∀ t, ‖g t‖ = 1) (hg' : ∀ t, ‖g' t‖ = 1) (t : ℕ) :
    ‖splice n g g' t‖ = 1 := by
  unfold splice
  split_ifs
  · exact hg _
  · exact hg' _

/-- A tree gives, against every learner, a finite sequence of losses at least as good as its mean. -/
theorem Win.exists_losses {C : ℝ} {S : Y} {W a : ℝ} (h : Win C S W a) {e₀ : Y} (he₀ : ‖e₀‖ = 1) :
    ∀ F : ℕ → (ℕ → Y) → Y → ℝ, Causal F → ∃ (T : ℕ) (g : ℕ → Y), (∀ t, ‖g t‖ = 1) ∧
      a ≤ paid F g T + ‖S + ∑ t ∈ range T, g t‖ - C * √(W + T) := by
  induction h with
  | stop S W => exact fun F _ => ⟨0, fun _ => e₀, fun _ => he₀, by simp [paid]⟩
  | @step S W a a' e he _ _ ih ih' =>
    intro F hF
    have cons : ∀ (y : Y) (T : ℕ) (g : ℕ → Y),
        paid F (splice 1 (fun _ => y) g) (1 + T) + ‖S + ∑ t ∈ range (1 + T), splice 1 (fun _ => y) g t‖
            - C * √(W + (1 + T : ℕ))
          = F 0 (fun _ => 0) y + (paid (UnknownHorizon.shift F 1 fun _ => y) g T
            + ‖S + y + ∑ t ∈ range T, g t‖ - C * √(W + 1 + T)) := fun y T g => by
      rw [paid_splice hF, sum_splice]
      have h1 : paid F (fun _ => y) 1 = F 0 (fun _ => 0) y := by
        simp only [paid, range_one, sum_singleton]
        rw [hF.past 0 _ (fun _ => 0) fun i hi => absurd hi (by omega)]
      rw [h1]
      simp only [range_one, sum_singleton, Nat.cast_add, Nat.cast_one, add_assoc]
      ring
    obtain ⟨T, g, hg, h1⟩ := ih _ (hF.shift 1 fun _ => e)
    obtain ⟨T', g', hg', h1'⟩ := ih' _ (hF.shift 1 fun _ => -e)
    have hodd := hF.odd 0 (fun _ => 0) e
    rw [sub_eq_add_neg S e] at h1'
    by_cases hc : (a + a') / 2 ≤ F 0 (fun _ => 0) e + a
    · refine ⟨1 + T, splice 1 (fun _ => e) g, norm_splice (fun _ => he) hg, ?_⟩
      rw [cons]
      linarith
    · refine ⟨1 + T', splice 1 (fun _ => -e) g', norm_splice (fun _ => by simpa using he) hg', ?_⟩
      rw [cons]
      push Not at hc
      linarith

end UnknownHorizon
