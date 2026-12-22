/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Body
public import UnknownHorizon.General.Ray
public import UnknownHorizon.Upper.Smooth

@[expose] public section

/-!
# From the trees to a learner: one step

The mean over the clock is a finite mean over a grid. `C` bounds the trees and
`V` is their value. For integers `r, P ≥ 1`

`avg r P S w = (1 / (r² P)) ∑_{i < r² P} V(S, w + i / r²)`

is the mean of `V` over a time `P`. Its change over the time `1/r²` is `(V(S, w) - V(S, w + P)) / (r² P)`, which moves
little with `S` and with `w`. This is what replaces a second derivative (`avg_round`).
-/

open Real Finset

namespace UnknownHorizon

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {H N : G → ℝ}

/-- The mean of the value over the times `w, w + 1/r², …`, `r² P` terms. -/
noncomputable def avg (H N : G → ℝ) (C : ℝ) (r P : ℕ) (S : G) (w : ℝ) : ℝ :=
  (∑ i ∈ range (r ^ 2 * P), homValue H N C S (w + i / (r : ℝ) ^ 2)) / ((r : ℝ) ^ 2 * P)

/-! ## Means of a decreasing function on a grid -/

/-- A longer mean of a decreasing sequence is smaller. -/
theorem mean_le_mean_of_le {v : ℕ → ℝ} (hv : Antitone v) {n n' : ℕ} (hn : 0 < n) (h : n ≤ n') :
    (∑ i ∈ range n', v i) / n' ≤ (∑ i ∈ range n, v i) / n := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hn.trans_le hm
    have h1 : (m : ℝ) * v m ≤ ∑ i ∈ range m, v i := by
      have := card_nsmul_le_sum (range m) v (v m) fun i hi => hv (mem_range.1 hi).le
      simpa using this
    rw [sum_range_succ, div_le_div_iff₀ (by positivity) hm0]
    push_cast
    nlinarith

/-- Refining the grid lowers the sum of a decreasing function. -/
theorem sum_refine_le {v : ℝ → ℝ} {w δ : ℝ} (hδ : 0 < δ) (hv : ∀ s s', w ≤ s → s ≤ s' → v s' ≤ v s) (a : ℕ)
    (ha : 0 < a) (n : ℕ) : ∑ i ∈ range (a * n), v (w + i * (δ / a)) ≤ a * ∑ i ∈ range n, v (w + i * δ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, mul_add]
    refine add_le_add ih ?_
    have h1 : ∀ i ∈ range a, v (w + ((a * n + i : ℕ) : ℝ) * (δ / a)) ≤ v (w + n * δ) := fun i _ => by
      have e : ((a * n + i : ℕ) : ℝ) * (δ / a) = n * δ + i * (δ / a) := by push_cast; field_simp
      rw [e]
      have h2 : 0 ≤ (i : ℝ) * (δ / a) := by positivity
      have h3 : 0 ≤ (n : ℝ) * δ := by positivity
      exact hv _ _ (by linarith) (by linarith)
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    simp

section

variable {C : ℝ} (hG : Gain H N) (hC : 0 ≤ C) (hT : TreeBound H N C)
include hG hC hT

theorem homValue_anti (S : G) {w w' : ℝ} (hw : 0 ≤ w) (h : w ≤ w') : homValue H N C S w' ≤ homValue H N C S w :=
  treeValue_anti hG (homBound hC hT) hC S hw h

theorem homValue_clock (S : G) {w w' : ℝ} (hw : 1 ≤ w) (h : w ≤ w') :
    homValue H N C S w ≤ homValue H N C S w' + C * ((w' - w) / 2) := by
  have h1 := treeValue_clock hG (homBound hC hT) hC S (by linarith) h
  have h2 : √w' - √w ≤ (w' - w) / 2 := by
    have a1 : √w ^ 2 = w := sq_sqrt (by linarith)
    have a2 : √w' ^ 2 = w' := sq_sqrt (by linarith)
    have a3 : 1 ≤ √w := one_le_sqrt.2 hw
    have a4 := sqrt_le_sqrt h
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  have h4 : homValue H N C S w ≤ homValue H N C S w' + C * (√w' - √w) := h1
  linarith

theorem homValue_lip (S S' : G) {w : ℝ} (hw : 0 ≤ w) : homValue H N C S w ≤ homValue H N C S' w + H (S - S') :=
  treeValue_lip hG (homBound hC hT) S S' hw

theorem homValue_le (S : G) {w : ℝ} (hw : 0 ≤ w) : homValue H N C S w ≤ H S := by
  have h1 := homValue_lip hG hC hT S 0 hw
  have h2 : homValue H N C 0 w ≤ 0 := treeValue_zero_le (homBound hC hT) hw
  rw [sub_zero] at h1
  linarith

theorem le_homValue (S : G) {w : ℝ} (hw : 0 ≤ w) : H S - C * √w ≤ homValue H N C S w :=
  le_treeValue hG (homBound hC hT) S hw

variable {r P : ℕ} (hr : 0 < r) (hP : 0 < P)
include hr hP

omit hG hC hT in
theorem grid_pos : (0 : ℝ) < (r : ℝ) ^ 2 * P := by
  have h1 : (0 : ℝ) < r := by exact_mod_cast hr
  have h2 : (0 : ℝ) < P := by exact_mod_cast hP
  positivity

theorem avg_le (S : G) {w : ℝ} (hw : 0 ≤ w) : avg H N C r P S w ≤ H S := by
  rw [avg, div_le_iff₀ (grid_pos hr hP)]
  refine (sum_le_card_nsmul (range (r ^ 2 * P)) _ (H S) fun i _ => ?_).trans (le_of_eq ?_)
  · exact homValue_le hG hC hT S (by positivity)
  · rw [card_range, nsmul_eq_mul]
    push_cast
    ring

theorem le_avg (S : G) {w : ℝ} (hw : 0 ≤ w) : H S - C * √(w + P) ≤ avg H N C r P S w := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [avg, le_div_iff₀ (grid_pos hr hP)]
  refine le_trans (le_of_eq ?_) (card_nsmul_le_sum (range (r ^ 2 * P)) _ (H S - C * √(w + P)) fun i hi => ?_)
  · rw [card_range, nsmul_eq_mul]
    push_cast
    ring
  · refine le_trans ?_ (le_homValue hG hC hT S (by positivity))
    have h1 : (i : ℝ) / (r : ℝ) ^ 2 ≤ P := by
      rw [div_le_iff₀ (by positivity)]
      have : (i : ℝ) ≤ ((r ^ 2 * P : ℕ) : ℝ) := by exact_mod_cast (mem_range.1 hi).le
      push_cast at this
      linarith
    have h2 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : w + (i : ℝ) / (r : ℝ) ^ 2 ≤ w + P)) hC
    linarith

/-- The mean decreases when the grid is refined and when it is made longer. -/
theorem avg_mono {a P' : ℕ} (ha : 0 < a) (hPP : P ≤ P') (S : G) {w : ℝ} (hw : 0 ≤ w) :
    avg H N C (a * r) P' S w ≤ avg H N C r P S w := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have har : 0 < a * r := Nat.mul_pos ha hr
  -- longer
  have h1 := mean_le_mean_of_le (v := fun i : ℕ => homValue H N C S (w + i / ((a * r : ℕ) : ℝ) ^ 2))
    (fun i j hij => homValue_anti hG hC hT S (by positivity) (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      gcongr)) (Nat.mul_pos (pow_pos har 2) hP) (Nat.mul_le_mul_left ((a * r) ^ 2) hPP)
  -- finer
  have h2 := sum_refine_le (v := homValue H N C S) (w := w) (δ := 1 / (r : ℝ) ^ 2) (by positivity)
    (fun s s' hs hss => homValue_anti hG hC hT S (hw.trans hs) hss) (a ^ 2) (by positivity) (r ^ 2 * P)
  have e1 : (a * r) ^ 2 * P = a ^ 2 * (r ^ 2 * P) := by ring
  rw [avg, avg]
  push_cast at h1 h2 ⊢
  refine h1.trans ?_
  rw [e1]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e2 : ∀ i : ℕ, w + (i : ℝ) / ((a : ℝ) * r) ^ 2 = w + i * (1 / (r : ℝ) ^ 2 / (a : ℝ) ^ 2) := fun i => by
    field_simp
  have e3 : ∀ i : ℕ, w + (i : ℝ) * (1 / (r : ℝ) ^ 2) = w + i / (r : ℝ) ^ 2 := fun i => by field_simp
  simp only [e2]
  simp only [e3] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (r : ℝ) ^ 2 * P)
  refine h3.trans (le_of_eq ?_)
  ring

/-- One step of size at most `1/r`. -/
theorem avg_step {y : G} (hy : N y ^ 2 ≤ 1 / (r : ℝ) ^ 2) (S : G) {w : ℝ} (hw : 0 ≤ w) :
    (avg H N C r P (S + y) (w + 1 / (r : ℝ) ^ 2) + avg H N C r P (S - y) (w + 1 / (r : ℝ) ^ 2)) / 2
      ≤ avg H N C r P S w := by
  have h0 := grid_pos (r := r) hr hP
  rw [avg, avg, avg, ← add_div, ← sum_add_distrib, div_div, mul_comm _ (2 : ℝ), ← div_div, sum_div]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) h0.le
  have h1 := treeValue_step (P := fun _ => True) hG (homBound hC hT) (y := y) trivial S
    (W := w + i / (r : ℝ) ^ 2) (by positivity)
  have hle : w + i / (r : ℝ) ^ 2 + N y ^ 2 ≤ w + 1 / (r : ℝ) ^ 2 + i / (r : ℝ) ^ 2 := by linarith
  have hge : 0 ≤ w + i / (r : ℝ) ^ 2 + N y ^ 2 := by positivity
  have h2 := homValue_anti hG hC hT (S + y) hge hle
  have h3 := homValue_anti hG hC hT (S - y) hge hle
  have h4 : (homValue H N C (S + y) (w + i / (r : ℝ) ^ 2 + N y ^ 2)
      + homValue H N C (S - y) (w + i / (r : ℝ) ^ 2 + N y ^ 2)) / 2 ≤ homValue H N C S (w + i / (r : ℝ) ^ 2) := h1
  linarith

/-- The change of the mean over the time `1/r²`. -/
noncomputable def drop (H N : G → ℝ) (C : ℝ) (r P : ℕ) (S : G) (w : ℝ) : ℝ :=
  (homValue H N C S w - homValue H N C S (w + P)) / ((r : ℝ) ^ 2 * P)

omit hG hC hT hP [Module ℝ G] in
theorem avg_sub_avg (S : G) (w : ℝ) :
    avg H N C r P S w - avg H N C r P S (w + 1 / (r : ℝ) ^ 2) = drop H N C r P S w := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [avg, avg, drop, ← sub_div]
  congr 1
  have e : ∀ i : ℕ, w + 1 / (r : ℝ) ^ 2 + i / (r : ℝ) ^ 2 = w + ((i + 1 : ℕ) : ℝ) / (r : ℝ) ^ 2 := fun i => by
    push_cast; ring
  simp only [e]
  rw [← sum_sub_distrib, sum_range_sub' (fun i : ℕ => homValue H N C S (w + i / (r : ℝ) ^ 2))]
  congr 2
  · simp
  · push_cast
    field_simp

theorem drop_nonneg (S : G) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ drop H N C r P S w :=
  div_nonneg (sub_nonneg.2 (homValue_anti hG hC hT S hw (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)])))
    (grid_pos hr hP).le

theorem drop_le (S : G) {w : ℝ} (hw : 1 ≤ w) : drop H N C r P S w ≤ C / 2 / (r : ℝ) ^ 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 := homValue_clock hG hC hT S hw (by linarith : w ≤ w + P)
  rw [drop, div_le_div_iff₀ (grid_pos hr hP) (by positivity)]
  rw [add_sub_cancel_left] at h1
  have h2 := mul_le_mul_of_nonneg_right (by linarith : homValue H N C S w - homValue H N C S (w + P) ≤ C * (P / 2))
    (by positivity : 0 ≤ (r : ℝ) ^ 2)
  refine h2.trans (le_of_eq ?_)
  ring

/-- The change in `S`. -/
theorem drop_space (S S' : G) {w : ℝ} (hw : 0 ≤ w) :
    drop H N C r P S w ≤ drop H N C r P S' w + 2 * N (S - S') / ((r : ℝ) ^ 2 * P) := by
  rw [drop, drop, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (grid_pos hr hP).le
  have h1 := homValue_lip hG hC hT S S' hw
  have h2 := homValue_lip hG hC hT S' S (by positivity : 0 ≤ w + (P : ℝ))
  have h3 := hG.pair (S - S')
  rw [neg_sub] at h3
  linarith

/-- The change in the clock, over a time at most `1`. -/
theorem drop_clock (S : G) {w w' : ℝ} (hw : 1 ≤ w) (h : w ≤ w') (h1 : w' ≤ w + 1) :
    drop H N C r P S w ≤ drop H N C r P S w' + C / 2 / ((r : ℝ) ^ 2 * P) := by
  rw [drop, drop, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (grid_pos hr hP).le
  have h2 := homValue_clock hG hC hT S hw h
  have h3 := homValue_anti hG hC hT S (by positivity : 0 ≤ w + (P : ℝ)) (by linarith : w + P ≤ w' + P)
  have h4 : C * ((w' - w) / 2) ≤ C * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hC
  linarith

/-- The change of the mean over `j` times `1/r²`. -/
theorem avg_clock (S : G) {w : ℝ} (hw : 1 ≤ w) (j : ℕ) (hj : (j : ℝ) / (r : ℝ) ^ 2 ≤ 1) :
    avg H N C r P S (w + j / (r : ℝ) ^ 2)
      ≤ avg H N C r P S w - j * (drop H N C r P S w - C / 2 / ((r : ℝ) ^ 2 * P)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 : (j : ℝ) / (r : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) / (r : ℝ) ^ 2 := by gcongr; linarith
    have h1 := ih (h0.trans hj)
    have h2 := avg_sub_avg (H := H) (N := N) (C := C) (P := P) hr S (w + j / (r : ℝ) ^ 2)
    have h3 := drop_clock hG hC hT hr hP S hw (by linarith [(by positivity : 0 ≤ (j : ℝ) / (r : ℝ) ^ 2)] :
      w ≤ w + j / (r : ℝ) ^ 2) (by linarith)
    have e : w + ((j + 1 : ℕ) : ℝ) / (r : ℝ) ^ 2 = w + j / (r : ℝ) ^ 2 + 1 / (r : ℝ) ^ 2 := by push_cast; ring
    rw [e]
    push_cast
    linarith

/-- The mean decreases with the clock. -/
theorem avg_anti (S : G) {w w' : ℝ} (hw : 0 ≤ w) (h : w ≤ w') : avg H N C r P S w' ≤ avg H N C r P S w := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (grid_pos hr hP).le
  exact homValue_anti hG hC hT S (by positivity) (by linarith)

omit hG hC hT hr hP [AddCommGroup G] [Module ℝ G] in
/-- Second differences at most `2 δ` up to `k + 1`. -/
theorem second_diff_upto {v : ℕ → ℝ} {δ : ℝ} (k : ℕ)
    (hv : ∀ i : ℕ, i + 2 ≤ k + 1 → v (i + 2) + v i ≤ 2 * v (i + 1) + 2 * δ) :
    v (k + 1) ≤ v 1 + k * (v 1 - v 0) + (k ^ 2 + k) * δ := by
  have hsum : ∀ i : ℕ, i ≤ k → v (i + 1) ≤ v 1 + i * (v 1 - v 0) + (i ^ 2 + i) * δ ∧
      v (i + 1) - v i ≤ v 1 - v 0 + 2 * i * δ := by
    intro i
    induction i with
    | zero => intro _; constructor <;> simp
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := hv i (by omega)
      push_cast
      constructor
      · linarith
      · linarith
  exact (hsum k le_rfl).1

omit hG hC hT hr hP [AddCommGroup G] [Module ℝ G] in
/-- The sum of the errors of a round. -/
theorem round_arith {C n r P d k j ζ ξ v₀ a b c e : ℝ} (hC : 0 ≤ C) (hn0 : 0 ≤ n) (hn1 : n ≤ 1) (hr1 : 1 ≤ r)
    (hP1 : 1 ≤ P) (hd0 : 0 ≤ d) (hd1 : d ≤ C / 2 / r ^ 2) (hk0 : 0 < k) (hk2 : k ≤ n * r + 1)
    (hj1 : j ≤ (n * r) ^ 2) (hj2 : (n * r) ^ 2 ≤ j + 1) (hζ : 0 ≤ ζ)
    (hend : b ≤ a + k * (a - v₀) + (k ^ 2 + k) * (d + 4 / (r ^ 2 * P)))
    (h1 : k * (a - v₀) ≤ k * ζ - ξ) (h2 : c ≤ b - j * (d - C / 2 / (r ^ 2 * P))) (h3 : e ≤ c) :
    ξ + e ≤ a + (4 + C / 2) * (n ^ 2 / P) + (3 * C + 20) / r + (r + 1) * ζ := by
  have hr' : 0 < r := by linarith
  have hP' : 0 < P := by linarith
  have hnr : n * r ≤ r := mul_le_of_le_one_left hr'.le hn1
  have hnr0 : 0 ≤ n * r := by positivity
  have s1 : k ^ 2 + k ≤ (n * r) ^ 2 + 5 * r := by
    have : k ^ 2 ≤ (n * r + 1) ^ 2 := pow_le_pow_left₀ hk0.le hk2 2
    linarith
  have s2 : (k ^ 2 + k - j) * d ≤ 3 * C / r := by
    have a1 : k ^ 2 + k - j ≤ 6 * r := by linarith
    calc (k ^ 2 + k - j) * d ≤ 6 * r * d := mul_le_mul_of_nonneg_right a1 hd0
      _ ≤ 6 * r * (C / 2 / r ^ 2) := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = 3 * C / r := by field_simp; ring
  have s3 : (k ^ 2 + k) * (4 / (r ^ 2 * P)) ≤ 4 * (n ^ 2 / P) + 20 / r := by
    have a1 := mul_le_mul_of_nonneg_right s1 (by positivity : 0 ≤ 4 / (r ^ 2 * P))
    have a2 : ((n * r) ^ 2 + 5 * r) * (4 / (r ^ 2 * P)) = 4 * (n ^ 2 / P) + 20 / (r * P) := by
      field_simp
      try ring
    have a3 : 20 / (r * P) ≤ 20 / r :=
      div_le_div_of_nonneg_left (by norm_num) hr' (le_mul_of_one_le_right hr'.le hP1)
    linarith
  have s4 : j * (C / 2 / (r ^ 2 * P)) ≤ C / 2 * (n ^ 2 / P) := by
    refine (mul_le_mul_of_nonneg_right hj1 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have s5 : k * ζ ≤ (r + 1) * ζ := mul_le_mul_of_nonneg_right (by linarith) hζ
  have s6 : (3 * C + 20) / r = 3 * C / r + 20 / r := by ring
  have s7 : (4 + C / 2) * (n ^ 2 / P) = 4 * (n ^ 2 / P) + C / 2 * (n ^ 2 / P) := by ring
  have s8 : (k ^ 2 + k) * (d + 4 / (r ^ 2 * P)) = (k ^ 2 + k - j) * d + j * d + (k ^ 2 + k) * (4 / (r ^ 2 * P)) := by
    ring
  rw [s8] at hend
  rw [mul_sub] at h2
  rw [s6, s7]
  linarith

/-- **One round.** `ξ g` is what the play costs, relative to the mean at `S`. -/
theorem avg_round {S : G} {W ζ : ℝ} (hW : 1 ≤ W) (hζ : 0 ≤ ζ) {ξ : G →ₗ[ℝ] ℝ}
    (hξ : ∀ g, avg H N C r P S W - ζ - ξ g ≤ avg H N C r P (S + g) W) {g : G} (hg : N g ≤ 1) :
    ξ g + avg H N C r P (S + g) (W + N g ^ 2) ≤ avg H N C r P S W
      + (4 + C / 2) * (N g ^ 2 / P) + (3 * C + 20) / r + (r + 1) * ζ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  set n := N g with hn
  have hn0 : 0 ≤ n := hG.N_nonneg g
  have hg0 := grid_pos (r := r) hr hP
  -- the number of steps
  set k := ⌊n * r⌋₊ + 1 with hk
  have hk0 : (0 : ℝ) < k := by rw [hk]; positivity
  have hk1 : n * r ≤ k := by rw [hk]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hk2 : (k : ℝ) ≤ n * r + 1 := by
    rw [hk]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ n * r)]
  set j := ⌊(n * r) ^ 2⌋₊ with hj
  have hj1 : (j : ℝ) ≤ (n * r) ^ 2 := Nat.floor_le (by positivity)
  have hj2 : (n * r) ^ 2 ≤ j + 1 := (Nat.lt_floor_add_one _).le
  set d := drop H N C r P (S + g) W with hd
  have hd0 : 0 ≤ d := drop_nonneg hG hC hT hr hP _ (by linarith)
  have hd1 : d ≤ C / 2 / (r : ℝ) ^ 2 := drop_le hG hC hT hr hP _ hW
  set M := (r : ℝ) ^ 2 * P with hM
  -- in space, at the clock `W`
  have hy : N ((1 / (k : ℝ)) • g) ^ 2 ≤ 1 / (r : ℝ) ^ 2 := by
    rw [hG.N_smul, abs_of_pos (by positivity), ← hn, mul_pow, div_pow, one_pow, ← mul_div_right_comm, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hk1 2
  set v : ℕ → ℝ := fun i => avg H N C r P (S + (((i : ℝ) - 1) / k) • g) W with hv
  have hdrop : ∀ i : ℕ, i ≤ k + 1 → drop H N C r P (S + (((i : ℝ) - 1) / k) • g) W ≤ d + 4 / M := fun i hi => by
    have h1 := drop_space hG hC hT hr hP (S + (((i : ℝ) - 1) / k) • g) (S + g) (by linarith : 0 ≤ W)
    refine h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hg0.le))
    have e : S + (((i : ℝ) - 1) / k) • g - (S + g) = (((i : ℝ) - 1) / k - 1) • g := by
      rw [sub_smul, one_smul]; abel
    rw [e, hG.N_smul, ← hn]
    have hi' : (i : ℝ) ≤ k + 1 := by exact_mod_cast hi
    have hk1' : (1 : ℝ) ≤ k := by rw [hk]; push_cast; linarith [(Nat.cast_nonneg ⌊n * r⌋₊ : (0 : ℝ) ≤ _)]
    have h2 : |((i : ℝ) - 1) / k - 1| ≤ 2 := by
      rw [abs_le]
      constructor
      · have : -1 ≤ ((i : ℝ) - 1) / k := by
          rw [le_div_iff₀ hk0]
          linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
        linarith
      · have : ((i : ℝ) - 1) / k ≤ 1 := by rw [div_le_one hk0]; linarith
        linarith
    have h3 : |((i : ℝ) - 1) / k - 1| * n ≤ 2 * 1 := mul_le_mul h2 hg hn0 zero_le_two
    linarith
  -- the second differences, up to the last step
  have hsec : ∀ i : ℕ, i + 2 ≤ k + 1 → v (i + 2) + v i ≤ 2 * v (i + 1) + 2 * (d + 4 / M) := fun i hi => by
    have h1 := avg_step hG hC hT hr hP hy (S + ((((i + 1 : ℕ) : ℝ) - 1) / k) • g) (by linarith : 0 ≤ W)
    have e1 : S + ((((i + 1 : ℕ) : ℝ) - 1) / k) • g + (1 / (k : ℝ)) • g = S + ((((i + 2 : ℕ) : ℝ) - 1) / k) • g := by
      rw [add_assoc, ← add_smul]
      congr 2
      push_cast
      ring
    have e2 : S + ((((i + 1 : ℕ) : ℝ) - 1) / k) • g - (1 / (k : ℝ)) • g = S + (((i : ℝ) - 1) / k) • g := by
      rw [add_sub_assoc, ← sub_smul]
      congr 2
      push_cast
      ring
    rw [e1, e2] at h1
    have h2 := avg_sub_avg (H := H) (N := N) (C := C) (P := P) hr (S + ((((i + 2 : ℕ) : ℝ) - 1) / k) • g) W
    have h3 := avg_sub_avg (H := H) (N := N) (C := C) (P := P) hr (S + (((i : ℝ) - 1) / k) • g) W
    have h4 := hdrop (i + 2) hi
    have h5 := hdrop i (by omega)
    simp only [hv]
    linarith
  have hend := second_diff_upto k hsec
  have v0 : v 0 = avg H N C r P (S + (-(1 / (k : ℝ))) • g) W := by
    simp only [hv]
    congr 3
    simp only [Nat.cast_zero]
    ring
  have v1 : v 1 = avg H N C r P S W := by simp [hv]
  have vk : v (k + 1) = avg H N C r P (S + g) W := by
    simp only [hv]
    congr 2
    push_cast
    rw [add_sub_cancel_right, div_self hk0.ne', one_smul]
  have h0 := hξ ((-(1 / (k : ℝ))) • g)
  rw [map_smul, smul_eq_mul, ← v0, ← v1] at h0
  have h1 : (k : ℝ) * (v 1 - v 0) ≤ k * ζ - ξ g := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : v 1 - v 0 ≤ ζ - 1 / (k : ℝ) * ξ g) hk0.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  rw [vk, v1] at hend
  rw [v1] at h1
  -- in the clock
  have hjr : (j : ℝ) / (r : ℝ) ^ 2 ≤ n ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact hj1
  have hn2 : n ^ 2 ≤ 1 := pow_le_one₀ hn0 hg
  have h2 := avg_clock hG hC hT hr hP (S + g) hW j (hjr.trans hn2)
  have h3 := avg_anti hG hC hT hr hP (S + g) (by positivity : 0 ≤ W + (j : ℝ) / (r : ℝ) ^ 2)
    (by linarith : W + (j : ℝ) / (r : ℝ) ^ 2 ≤ W + n ^ 2)
  rw [← hd] at h2
  exact round_arith hC hn0 hg hr1 hP1 hd0 hd1 hk0 hk2 hj1 hj2 hζ hend h1 h2 h3

end

end UnknownHorizon
