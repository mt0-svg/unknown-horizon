/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Value
public import UnknownHorizon.Lower.Game

@[expose] public section

/-!
# From a learner to the dyadic martingales

If a learner has regret at most `C √T + M` against every sequence of losses with
`N(g_t) = 1`, then `E H(Z) ≤ C E √τ` for every finite dyadic tree with steps of any size (`TreeBound`): a step `y` is
replaced by a walk with unit steps in the direction of `y`, whose mean time is `N(y)²`.
-/

open Real Finset

namespace UnknownHorizon

/-! ## Exit from an interval with two slopes -/

/-- The walk along `u` until `± L u`, against affine bounds in time with one slope at each end. -/
theorem exit_two {G : Type*} [AddCommGroup G] [Module ℝ G] {v : G → ℝ → ℝ} {C : ℝ} {S u : G} (L : ℕ)
    {W a a' l l' : ℝ} (hW : 0 ≤ W) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (hstep : ∀ S W, 0 ≤ W → (v (S + u) (W + 1) + v (S - u) (W + 1)) / 2 ≤ v S W)
    (hlow : ∀ S W, 0 ≤ W → -(C * √W) ≤ v S W)
    (h1 : ∀ n : ℕ, a - l * n ≤ v (S + (L : ℝ) • u) (W + n))
    (h2 : ∀ n : ℕ, a' - l' * n ≤ v (S - (L : ℝ) • u) (W + n)) :
    (a + a') / 2 - (l + l') / 2 * L ^ 2 ≤ v S W := by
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
    (φ := fun j n => (a + a') / 2 + (a - a') / (2 * L) * j - (l + l') / 2 * (n + L ^ 2 - (j : ℝ) ^ 2)
      - (l - l') / (2 * L) * (j * (n + (L ^ 2 - (j : ℝ) ^ 2) / 3)))
    (ψ := fun j n => n + (L : ℝ) ^ 2 - (j : ℝ) ^ 2)
    (D := fun j _ => -(L : ℤ) < j ∧ j < L)
    (R := fun j _ => -(L : ℤ) ≤ j ∧ j ≤ L)
    (j := 0) (n := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Int.cast_zero, Nat.cast_zero, add_zero, zero_smul, mul_zero, zero_mul] at key
    linarith
  · intro j n _ hd
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · intro j n _ _
    simp only [c1, c2, c3]
    have := hstep (S + (j : ℝ) • u) (W + n) (by linarith [hn n])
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
      have h4 : (l - l') / (2 * L) * (L * (n + ((L : ℝ) ^ 2 - L ^ 2) / 3)) = (l - l') / 2 * n := by
        field_simp
        ring
      simp only [Int.cast_natCast]
      rw [h4]
      exact ⟨by linarith [h1 n], by linarith [hn n]⟩
    · have h3 : (a - a') / (2 * L) * (-(L : ℝ)) = -((a - a') / 2) := by field_simp
      have h4 : (l - l') / (2 * L) * (-(L : ℝ) * (n + ((L : ℝ) ^ 2 - L ^ 2) / 3)) = -((l - l') / 2 * n) := by
        field_simp
        ring
      simp only [Int.cast_neg, Int.cast_natCast, neg_smul, neg_sq, ← sub_eq_add_neg]
      rw [h4]
      exact ⟨by linarith [h2 n], by linarith [hn n]⟩
  · intro η hη
    obtain ⟨M, hM⟩ := exists_sqrt_le (|a| + |a'|) C hW hη
    refine ⟨M, fun j n hMn hR _ => ?_⟩
    beta_reduce at hR ⊢
    have h3 := hM n hMn
    have h4 := hlow (S + (j : ℝ) • u) (W + n) (by linarith [hn n])
    have j1 : -(L : ℝ) ≤ j := by exact_mod_cast hR.1
    have j2 : (j : ℝ) ≤ L := by exact_mod_cast hR.2
    have h6 : 0 ≤ (L : ℝ) ^ 2 - (j : ℝ) ^ 2 := by nlinarith
    have h8 := mul_nonneg hη.le h6
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = j / L := ⟨_, rfl⟩
    have s1 : -1 ≤ s := by rw [hs, le_div_iff₀ hL']; linarith
    have s2 : s ≤ 1 := by rw [hs, div_le_one hL']; exact j2
    have h9 : (a - a') / (2 * L) * j ≤ |a - a'| / 2 := by
      have h10 : (a - a') / (2 * L) * j = (a - a') * s / 2 := by rw [hs]; field_simp
      have h12 : (a - a') * s ≤ |a - a'| * 1 :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨s1, s2⟩) (abs_nonneg _))
      linarith
    have h10 := abs_sub a a'
    have h11 := le_abs_self a
    have h12 := le_abs_self a'
    have h13 : (l - l') / (2 * L) * (j * (n + (L ^ 2 - (j : ℝ) ^ 2) / 3))
        = (l - l') / 2 * s * n + (l - l') / 2 * s * ((L ^ 2 - (j : ℝ) ^ 2) / 3) := by
      rw [hs]; field_simp
    have h14 : 0 ≤ (l + l') / 2 + (l - l') / 2 * s := by nlinarith
    have h15 : 0 ≤ (l + l') / 2 + (l - l') / 2 * s / 3 := by nlinarith
    have h16 := mul_nonneg h14 (hn n)
    have h17 := mul_nonneg h15 h6
    rw [h13]
    nlinarith
  · simp

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {H N : G → ℝ}

/-! ## Learners -/

/-- A learner seen from the losses: `F t g y` is what it pays at round `t` when the losses are `g` and the loss of the
round is `y`. It depends on the past only, is odd in `y`, and is at least `- H y`. -/
structure GenLearner (H : G → ℝ) (F : ℕ → (ℕ → G) → G → ℝ) : Prop where
  past : ∀ t g g', (∀ i < t, g i = g' i) → F t g = F t g'
  odd : ∀ t g y, F t g (-y) = -F t g y
  low : ∀ t g y, -H y ≤ F t g y

omit [Module ℝ G] in
theorem GenLearner.shift {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F) (n : ℕ) (g : ℕ → G) :
    GenLearner H (shift F n g) where
  past t g₁ g₂ h := hF.past _ _ _ fun i hi => by
    unfold splice
    split_ifs with h1
    · rfl
    · exact h _ (by omega)
  odd _ _ _ := hF.odd _ _ _
  low _ _ _ := hF.low _ _ _

omit [Module ℝ G] in
theorem GenLearner.paid_splice {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F) (n T : ℕ) (g g' : ℕ → G) :
    paid F (splice n g g') (n + T) = paid F g n + paid (UnknownHorizon.shift F n g) g' T := by
  unfold paid
  rw [sum_range_add]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [hF.past t (splice n g g') g fun i hi => by simp [splice, hi.trans ht]]
    simp [splice, ht]
  · exact sum_congr rfl fun t _ => by simp [UnknownHorizon.shift, splice]

omit [Module ℝ G] in
theorem sum_splice' (n T : ℕ) (g g' : ℕ → G) :
    ∑ t ∈ range (n + T), splice n g g' t = ∑ t ∈ range n, g t + ∑ t ∈ range T, g' t := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun t ht => by simp [splice, mem_range.1 ht]
  · exact sum_congr rfl fun t _ => by simp [splice]

omit [AddCommGroup G] [Module ℝ G] in
theorem unit_splice {n : ℕ} {g g' : ℕ → G} (hg : ∀ t, N (g t) = 1) (hg' : ∀ t, N (g' t) = 1) (t : ℕ) :
    N (splice n g g' t) = 1 := by
  unfold splice
  split_ifs
  · exact hg _
  · exact hg' _

/-- A tree with unit steps gives, against every learner, a finite sequence of losses at least as good as its mean. -/
theorem exists_losses (hG : Gain H N) {C : ℝ} {e₀ : G} (he₀ : N e₀ = 1) {t : FairTree G}
    (ht : t.All fun y => N y = 1) (S : G) (W : ℝ) :
    ∀ F : ℕ → (ℕ → G) → G → ℝ, GenLearner H F → ∃ (T : ℕ) (g : ℕ → G), (∀ t, N (g t) = 1) ∧
      t.mean N (fun Z τ => H Z - C * √τ) S W
        ≤ paid F g T + H (S + ∑ t ∈ range T, g t) - C * √(W + T) := by
  induction t generalizing S W with
  | leaf => exact fun F _ => ⟨0, fun _ => e₀, fun _ => he₀, by simp [paid]⟩
  | node e p q ihp ihq =>
    intro F hF
    obtain ⟨he, hp, hq⟩ := ht
    have cons : ∀ (y : G) (T : ℕ) (g : ℕ → G),
        paid F (splice 1 (fun _ => y) g) (1 + T) + H (S + ∑ t ∈ range (1 + T), splice 1 (fun _ => y) g t)
            - C * √(W + (1 + T : ℕ))
          = F 0 (fun _ => 0) y + (paid (UnknownHorizon.shift F 1 fun _ => y) g T
            + H (S + y + ∑ t ∈ range T, g t) - C * √(W + 1 + T)) := fun y T g => by
      rw [hF.paid_splice, sum_splice']
      have h1 : paid F (fun _ => y) 1 = F 0 (fun _ => 0) y := by
        simp only [paid, range_one, sum_singleton]
        rw [hF.past 0 _ (fun _ => 0) fun i hi => absurd hi (by omega)]
      rw [h1]
      simp only [range_one, sum_singleton, Nat.cast_add, Nat.cast_one, add_assoc]
      ring
    obtain ⟨T, g, hg, h1⟩ := ihp hp (S + e) (W + 1) _ (hF.shift 1 fun _ => e)
    obtain ⟨T', g', hg', h1'⟩ := ihq hq (S - e) (W + 1) _ (hF.shift 1 fun _ => -e)
    have hodd := hF.odd 0 (fun _ => 0) e
    rw [FairTree.mean_node, he, one_pow]
    set a := p.mean N (fun Z τ => H Z - C * √τ) (S + e) (W + 1)
    set a' := q.mean N (fun Z τ => H Z - C * √τ) (S - e) (W + 1)
    rw [sub_eq_add_neg S e] at h1'
    by_cases hc : (a + a') / 2 ≤ F 0 (fun _ => 0) e + a
    · refine ⟨1 + T, splice 1 (fun _ => e) g, unit_splice (fun _ => he) hg, ?_⟩
      rw [cons]
      linarith
    · refine ⟨1 + T', splice 1 (fun _ => -e) g', unit_splice (fun _ => by rw [hG.N_neg, he]) hg', ?_⟩
      rw [cons]
      push Not at hc
      linarith

/-! ## Steps of any size -/

/-- The value of the game with unit steps, against the mean of a tree with steps of any size, scaled by `ρ`. -/
theorem rounded (hG : Gain H N) {C M ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) {e₀ : G} (he₀ : N e₀ = 1)
    (hM : ∀ t : FairTree G, t.All (fun y => N y = 1) → ∀ W, 0 ≤ W → t.mean N (fun Z τ => H Z - C * √τ) 0 W ≤ M)
    (t : FairTree G) : ∀ (z S : G) (V d : ℝ), 0 ≤ V → H (ρ • z - S) ≤ d → ∀ n : ℕ,
      t.mean N (fun Z τ => ρ * H Z - C * √(1 + ρ ^ 2 * τ)) z V
          - t.mean N (fun _ τ => C / (2 * √(1 + ρ ^ 2 * τ))) z V * (n - ρ ^ 2 * V) - (d + 2 * t.depth)
        ≤ treeValue (fun y => N y = 1) H N C S (1 + n) := by
  induction t with
  | leaf =>
    intro z S V d hV hd n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine le_trans ?_ (le_treeValue hG hM S (by linarith : (0 : ℝ) ≤ 1 + n))
    simp only [FairTree.mean_leaf, FairTree.depth, Nat.cast_zero, mul_zero, add_zero]
    have h1 := hG.le_add_sub (ρ • z) S
    rw [hG.smul ρ z hρ] at h1
    have hw : 0 < 1 + ρ ^ 2 * V := by positivity
    set w := 1 + ρ ^ 2 * V with hwdef
    have hs : 0 < √w := sqrt_pos.2 hw
    have h2 : √(1 + (n : ℝ)) ≤ √w + 1 / (2 * √w) * (n - ρ ^ 2 * V) := by
      have e1 : √w ^ 2 = w := sq_sqrt hw.le
      have e2 : √(1 + (n : ℝ)) ^ 2 = 1 + n := sq_sqrt (by linarith)
      have e3 : √w + 1 / (2 * √w) * (n - ρ ^ 2 * V) = (2 * √w ^ 2 + (n - ρ ^ 2 * V)) / (2 * √w) := by
        field_simp
      rw [e3, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (√(1 + (n : ℝ)) - √w)]
    have h3 := mul_le_mul_of_nonneg_left h2 hC
    have h4 : C * (√w + 1 / (2 * √w) * (n - ρ ^ 2 * V)) = C * √w + C / (2 * √w) * (n - ρ ^ 2 * V) := by
      field_simp
    linarith
  | node y p q ihp ihq =>
    intro z S V d hV hd n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    -- the direction and the length of the walk
    obtain ⟨u, L, hu, hL, hr⟩ : ∃ (u : G) (L : ℕ), N u = 1 ∧ (L : ℝ) ≤ ρ * N y ∧ N (ρ • y - (L : ℝ) • u) ≤ 1 := by
      by_cases hy : N y = 0
      · refine ⟨e₀, 0, he₀, by simp [hy], ?_⟩
        rw [Nat.cast_zero, zero_smul, sub_zero, hG.N_smul, hy]
        simp
      · have hy0 : 0 < N y := lt_of_le_of_ne (hG.N_nonneg y) (Ne.symm hy)
        refine ⟨(N y)⁻¹ • y, ⌊ρ * N y⌋₊, ?_, Nat.floor_le (by positivity), ?_⟩
        · rw [hG.N_smul, abs_of_pos (inv_pos.2 hy0), inv_mul_cancel₀ hy]
        · rw [smul_smul, ← sub_smul, hG.N_smul]
          have h1 := Nat.floor_le (by positivity : 0 ≤ ρ * N y)
          have h2 := Nat.lt_floor_add_one (ρ * N y)
          rw [← abs_of_pos hy0, ← abs_mul, abs_of_pos hy0, sub_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one, abs_le]
          constructor <;> linarith
    have hV' : 0 ≤ V + N y ^ 2 := by positivity
    have hd1 : H (ρ • (z + y) - (S + (L : ℝ) • u)) ≤ d + 2 := by
      have h1 := hG.add_le (ρ • z - S) (ρ • y - (L : ℝ) • u)
      have h2 := hG.le_two (ρ • y - (L : ℝ) • u)
      rw [show ρ • z - S + (ρ • y - (L : ℝ) • u) = ρ • (z + y) - (S + (L : ℝ) • u) by
        rw [smul_add]; abel] at h1
      linarith
    have hd2 : H (ρ • (z - y) - (S - (L : ℝ) • u)) ≤ d + 2 := by
      have h1 := hG.add_le (ρ • z - S) (-(ρ • y - (L : ℝ) • u))
      have h2 := hG.neg_le_two (ρ • y - (L : ℝ) • u)
      rw [show ρ • z - S + -(ρ • y - (L : ℝ) • u) = ρ • (z - y) - (S - (L : ℝ) • u) by
        rw [smul_sub]; abel] at h1
      linarith
    have i1 := ihp (z + y) (S + (L : ℝ) • u) (V + N y ^ 2) (d + 2) hV' hd1
    have i2 := ihq (z - y) (S - (L : ℝ) • u) (V + N y ^ 2) (d + 2) hV' hd2
    simp only [FairTree.mean_node, FairTree.depth]
    have l0 : ∀ (t : FairTree G) (S : G), 0 ≤ t.mean N (fun _ τ => C / (2 * √(1 + ρ ^ 2 * τ))) S (V + N y ^ 2) :=
      fun t S => by
        rw [← t.mean_const (N := N) 0 S (V + N y ^ 2)]
        exact t.mean_mono (fun Z τ _ => by positivity) S
    have l1 := l0 p (z + y)
    have l2 := l0 q (z - y)
    set A := p.mean N (fun Z τ => ρ * H Z - C * √(1 + ρ ^ 2 * τ)) (z + y) (V + N y ^ 2)
    set A' := q.mean N (fun Z τ => ρ * H Z - C * √(1 + ρ ^ 2 * τ)) (z - y) (V + N y ^ 2)
    set l := p.mean N (fun _ τ => C / (2 * √(1 + ρ ^ 2 * τ))) (z + y) (V + N y ^ 2)
    set l' := q.mean N (fun _ τ => C / (2 * √(1 + ρ ^ 2 * τ))) (z - y) (V + N y ^ 2)
    have m1 : (p.depth : ℝ) ≤ (max p.depth q.depth : ℕ) := by exact_mod_cast le_max_left _ _
    have m2 : (q.depth : ℝ) ≤ (max p.depth q.depth : ℕ) := by exact_mod_cast le_max_right _ _
    push_cast at m1 m2 ⊢
    set m := max (p.depth : ℝ) (q.depth : ℝ)
    have key := exit_two (v := treeValue (fun y => N y = 1) H N C) (C := C) (S := S) (u := u) L
      (W := 1 + (n : ℝ)) (a := A - l * (n - ρ ^ 2 * (V + N y ^ 2)) - (d + 2 * (m + 1)))
      (a' := A' - l' * (n - ρ ^ 2 * (V + N y ^ 2)) - (d + 2 * (m + 1))) (l := l) (l' := l')
      (by linarith) l1 l2
      (fun S W hW => by have := treeValue_step hG hM hu S hW; rwa [hu, one_pow] at this)
      (fun S W hW => by linarith [le_treeValue hG hM S hW, hG.nonneg S])
      (fun k => by
        have := i1 (n + k)
        push_cast at this
        rw [← add_assoc] at this
        refine le_trans ?_ this
        nlinarith)
      (fun k => by
        have := i2 (n + k)
        push_cast at this
        rw [← add_assoc] at this
        refine le_trans ?_ this
        nlinarith)
    refine le_trans ?_ key
    have hL2 : (L : ℝ) ^ 2 ≤ ρ ^ 2 * N y ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg L) hL 2
    have := mul_le_mul_of_nonneg_left hL2 (by linarith : 0 ≤ (l + l') / 2)
    nlinarith

/-- If all the losses have `N = 0`, the gain is odd and its mean does not move. -/
theorem treeBound_of_zero (hG : Gain H N) (h0 : ∀ y, N y = 0) {C : ℝ} : TreeBound H N C := fun t => by
  have hH : ∀ S, H S = 0 := fun S =>
    le_antisymm (by have := hG.le_two S; rwa [h0, mul_zero] at this) (hG.nonneg S)
  have e1 : t.mean N (fun S _ => H S) 0 0 = 0 := by simp [hH]
  have e2 : ∀ (t : FairTree G) (S : G), t.mean N (fun _ V => √V) S 0 = 0 := fun t => by
    induction t with
    | leaf => intro S; simp
    | node y p q ihp ihq => intro S; simp [h0, ihp, ihq]
  rw [e1, e2, mul_zero]

/-- **From a learner to the trees.** -/
theorem treeBound_of_learner (hG : Gain H N) {F : ℕ → (ℕ → G) → G → ℝ} (hF : GenLearner H F) {C M : ℝ} (hC : 0 ≤ C)
    (h : ∀ (g : ℕ → G), (∀ t, N (g t) = 1) → ∀ T : ℕ, paid F g T + H (∑ t ∈ range T, g t) ≤ C * √T + M) :
    TreeBound H N C := by
  by_cases h0 : ∀ y, N y = 0
  · exact treeBound_of_zero hG h0
  push Not at h0
  obtain ⟨y, hy⟩ := h0
  obtain ⟨e₀, he₀⟩ := hG.exists_unit hy
  have hM : ∀ t : FairTree G, t.All (fun y => N y = 1) → ∀ W, 0 ≤ W →
      t.mean N (fun Z τ => H Z - C * √τ) 0 W ≤ M := fun t ht W hW => by
    obtain ⟨T, g, hg, h1⟩ := exists_losses hG (C := C) he₀ ht 0 W F hF
    rw [zero_add] at h1
    have h2 := h g hg T
    have h3 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : (T : ℝ) ≤ W + T)) hC
    linarith
  intro t
  set a := t.mean N (fun S _ => H S) 0 0 with ha
  set b := t.mean N (fun _ V => √V) 0 0 with hb
  have key : ∀ ρ : ℝ, 0 ≤ ρ → ρ * (a - C * b) ≤ M + C + 2 * t.depth := fun ρ hρ => by
    have h1 := rounded hG hC hρ he₀ hM t 0 0 0 0 le_rfl (by simp [hG.zero]) 0
    have h2 := treeValue_zero_le (H := H) (N := N) (C := C) (P := fun y => N y = 1) hM (zero_le_one' ℝ)
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add] at h1
    have h3 : ρ * (a - C * b) - C ≤ t.mean N (fun Z τ => ρ * H Z - C * √(1 + ρ ^ 2 * τ)) 0 0 := by
      have e : ρ * (a - C * b) - C = t.mean N (fun Z τ => ρ * (H Z - C * √τ) + -C) 0 0 := by
        rw [t.mean_add (fun Z τ => ρ * (H Z - C * √τ)) (fun _ _ => -C), t.mean_const,
          t.mean_mul ρ (fun Z τ => H Z - C * √τ), t.mean_sub_mul C (fun Z _ => H Z) (fun _ τ => √τ)]
        ring
      rw [e]
      refine t.mean_mono (fun Z τ hτ => ?_) 0
      have h4 : √(1 + ρ ^ 2 * τ) ≤ 1 + ρ * √τ := by
        refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have := sq_sqrt hτ
        nlinarith [mul_nonneg hρ (sqrt_nonneg τ)]
      have := mul_le_mul_of_nonneg_left h4 hC
      linarith
    linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < a - C * b := by linarith
  have h1 := key ((|M + C + 2 * t.depth| + 1) / (a - C * b)) (by positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at h1
  linarith [le_abs_self (M + C + 2 * (t.depth : ℝ))]

end UnknownHorizon
