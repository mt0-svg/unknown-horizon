/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Tree

@[expose] public section

/-!
# The value of the trees

`treeValue P H N C S W` is the supremum of the mean of `H Z - C √τ` over the trees from the point `S` with the clock at
`W`, whose steps are in `P`: all the steps, or the steps with `N y = 1`, which are the rounds of the game.
-/

open Real

namespace UnknownHorizon

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- The supremum of the means of `H Z - C √τ` over the trees with steps in `P`. -/
noncomputable def treeValue (P : G → Prop) (H N : G → ℝ) (C : ℝ) (S : G) (W : ℝ) : ℝ :=
  sSup {a | ∃ t : FairTree G, t.All P ∧ t.mean N (fun Z τ => H Z - C * √τ) S W = a}

section

variable {P : G → Prop} {H N : G → ℝ} {C M : ℝ} (hG : Gain H N)
  (hM : ∀ t : FairTree G, t.All P → ∀ W, 0 ≤ W → t.mean N (fun Z τ => H Z - C * √τ) 0 W ≤ M)
include hG

/-- Moving the start of a tree costs at most `H` of the move. -/
theorem mean_le_mean_add (t : FairTree G) (S S' : G) (W : ℝ) :
    t.mean N (fun Z τ => H Z - C * √τ) S W ≤ t.mean N (fun Z τ => H Z - C * √τ) S' W + H (S - S') := by
  have h1 := t.mean_shift (N := N) (fun Z τ => H Z - C * √τ) S' (S - S') W 0
  rw [add_sub_cancel, add_zero] at h1
  rw [h1, ← t.mean_const (N := N) (H (S - S')) S' W, ← FairTree.mean_add]
  refine t.mean_mono (fun Z τ _ => ?_) S'
  rw [add_zero]
  linarith [hG.add_le Z (S - S')]

include hM

theorem mean_le_of_bound {t : FairTree G} (ht : t.All P) (S : G) {W : ℝ} (hW : 0 ≤ W) :
    t.mean N (fun Z τ => H Z - C * √τ) S W ≤ M + H S := by
  have h1 := mean_le_mean_add hG (C := C) t S 0 W
  rw [sub_zero] at h1
  linarith [hM t ht W hW]

theorem mean_le_treeValue {t : FairTree G} (ht : t.All P) (S : G) {W : ℝ} (hW : 0 ≤ W) :
    t.mean N (fun Z τ => H Z - C * √τ) S W ≤ treeValue P H N C S W := by
  refine le_csSup ⟨M + H S, ?_⟩ ⟨t, ht, rfl⟩
  rintro a ⟨t, ht, rfl⟩
  exact mean_le_of_bound hG hM ht S hW

omit hG hM [Module ℝ G] in
theorem treeValue_le {S : G} {W a : ℝ}
    (h : ∀ t : FairTree G, t.All P → t.mean N (fun Z τ => H Z - C * √τ) S W ≤ a) :
    treeValue P H N C S W ≤ a := by
  refine csSup_le ⟨_, .leaf, trivial, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

theorem le_treeValue (S : G) {W : ℝ} (hW : 0 ≤ W) : H S - C * √W ≤ treeValue P H N C S W :=
  mean_le_treeValue hG hM (t := .leaf) trivial S hW

omit hG [Module ℝ G] in
theorem treeValue_zero_le {W : ℝ} (hW : 0 ≤ W) : treeValue P H N C 0 W ≤ M :=
  treeValue_le fun t ht => hM t ht W hW

theorem treeValue_lip (S S' : G) {W : ℝ} (hW : 0 ≤ W) :
    treeValue P H N C S W ≤ treeValue P H N C S' W + H (S - S') :=
  treeValue_le fun t ht => (mean_le_mean_add hG t S S' W).trans
    (add_le_add_left (mean_le_treeValue hG hM ht S' hW) _)

theorem treeValue_step {y : G} (hy : P y) (S : G) {W : ℝ} (hW : 0 ≤ W) :
    (treeValue P H N C (S + y) (W + N y ^ 2) + treeValue P H N C (S - y) (W + N y ^ 2)) / 2
      ≤ treeValue P H N C S W := by
  have h1 : treeValue P H N C (S + y) (W + N y ^ 2)
      ≤ 2 * treeValue P H N C S W - treeValue P H N C (S - y) (W + N y ^ 2) := by
    refine treeValue_le fun t ht => ?_
    have h2 : treeValue P H N C (S - y) (W + N y ^ 2)
        ≤ 2 * treeValue P H N C S W - t.mean N (fun Z τ => H Z - C * √τ) (S + y) (W + N y ^ 2) := by
      refine treeValue_le fun t' ht' => ?_
      have := mean_le_treeValue hG hM (t := .node y t t') ⟨hy, ht, ht'⟩ S hW
      rw [FairTree.mean_node] at this
      linarith
    linarith
  linarith

/-- The value is above its mean over the leaves of any tree. -/
theorem mean_treeValue_le {t : FairTree G} (ht : t.All P) (S : G) {W : ℝ} (hW : 0 ≤ W) :
    t.mean N (treeValue P H N C) S W ≤ treeValue P H N C S W := by
  induction t generalizing S W with
  | leaf => exact le_rfl
  | node y p q ihp ihq =>
    have hW' : 0 ≤ W + N y ^ 2 := by positivity
    have h1 := ihp ht.2.1 (S + y) hW'
    have h2 := ihq ht.2.2 (S - y) hW'
    have h3 := treeValue_step hG hM ht.1 S hW
    rw [FairTree.mean_node]
    linarith

/-- The value decreases with the clock. -/
theorem treeValue_anti (hC : 0 ≤ C) (S : G) {W W' : ℝ} (hW : 0 ≤ W) (h : W ≤ W') :
    treeValue P H N C S W' ≤ treeValue P H N C S W := by
  refine treeValue_le fun t ht => le_trans ?_ (mean_le_treeValue hG hM ht S hW)
  have h1 := t.mean_shift (N := N) (fun Z τ => H Z - C * √τ) S 0 W (W' - W)
  rw [add_zero, add_sub_cancel] at h1
  rw [h1]
  refine t.mean_mono (fun Z τ _ => ?_) S
  rw [add_zero]
  have := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : τ ≤ τ + (W' - W))) hC
  linarith

/-- The value decreases with the clock no faster than `C √W`. -/
theorem treeValue_clock (hC : 0 ≤ C) (S : G) {W W' : ℝ} (hW : 0 ≤ W) (h : W ≤ W') :
    treeValue P H N C S W ≤ treeValue P H N C S W' + C * (√W' - √W) := by
  refine treeValue_le fun t ht => ?_
  have h0 := mean_le_treeValue hG hM ht S (hW.trans h)
  have h1 := t.mean_shift (N := N) (fun Z τ => H Z - C * √τ) S 0 W (W' - W)
  rw [add_zero, add_sub_cancel] at h1
  rw [h1] at h0
  refine le_trans ?_ (add_le_add_left h0 _)
  rw [← t.mean_const (N := N) (C * (√W' - √W)) S W, ← FairTree.mean_add]
  refine t.mean_mono (fun Z τ hτ => ?_) S
  rw [add_zero]
  have h2 : √(τ + (W' - W)) - √τ ≤ √W' - √W := by
    have a1 : √τ ^ 2 = τ := sq_sqrt (hW.trans hτ)
    have a2 : √W ^ 2 = W := sq_sqrt hW
    have a3 : √W' ^ 2 = W' := sq_sqrt (hW.trans h)
    have a4 : √(τ + (W' - W)) ^ 2 = τ + (W' - W) := sq_sqrt (by linarith)
    have a5 := sqrt_le_sqrt hτ
    have a6 := sqrt_le_sqrt h
    have a7 := sqrt_nonneg W
    have a8 : √W' ≤ √(τ + (W' - W)) := sqrt_le_sqrt (by linarith)
    by_contra hlt
    push Not at hlt
    nlinarith
  have := mul_le_mul_of_nonneg_left h2 hC
  linarith

/-- Homogeneity, for the trees with all the steps. -/
theorem treeValue_smul (hP : ∀ (r : ℝ) y, P y → P (r • y)) {r : ℝ} (hr : 0 < r) (S : G) {W : ℝ} (hW : 0 ≤ W) :
    treeValue P H N C (r • S) (r ^ 2 * W) = r * treeValue P H N C S W := by
  have scale_all : ∀ (r : ℝ) (t : FairTree G), t.All P → (t.scale r).All P := fun r t => by
    induction t with
    | leaf => exact fun _ => trivial
    | node y p q ihp ihq => exact fun h => ⟨hP r y h.1, ihp h.2.1, ihq h.2.2⟩
  have key : ∀ (r : ℝ), 0 < r → ∀ (S : G) (W : ℝ), 0 ≤ W →
      r * treeValue P H N C S W ≤ treeValue P H N C (r • S) (r ^ 2 * W) := fun r hr S W hW => by
    rw [← le_div_iff₀' hr]
    refine treeValue_le fun t ht => ?_
    rw [le_div_iff₀' hr, ← FairTree.mean_mul]
    refine le_trans (le_of_eq ?_) (mean_le_treeValue hG hM (scale_all r t ht) (r • S) (by positivity))
    rw [t.mean_scale (fun y => hG.N_smul r y)]
    refine t.mean_congr (fun Z τ _ => ?_) S
    rw [hG.smul r Z hr.le, sqrt_mul (sq_nonneg r), sqrt_sq hr.le]
    ring
  refine le_antisymm ?_ (key r hr S W hW)
  have h1 := key r⁻¹ (inv_pos.2 hr) (r • S) (r ^ 2 * W) (by positivity)
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow,
    one_mul, inv_mul_le_iff₀ hr] at h1
  exact h1

end

/-! ## All the steps -/

/-- The constant `C` bounds the mean of `H` by the mean of the square root of the clock. -/
def TreeBound (H N : G → ℝ) (C : ℝ) : Prop :=
  ∀ t : FairTree G, t.mean N (fun S _ => H S) 0 0 ≤ C * t.mean N (fun _ V => √V) 0 0

omit [Module ℝ G] in
theorem TreeBound.mean_le {H N : G → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : TreeBound H N C) (t : FairTree G) {W : ℝ}
    (hW : 0 ≤ W) : t.mean N (fun Z τ => H Z - C * √τ) 0 W ≤ 0 := by
  have h1 := t.mean_shift (N := N) (fun Z τ => H Z - C * √τ) 0 0 0 W
  rw [add_zero, zero_add] at h1
  have h2 := h t
  have h3 : t.mean N (fun Z τ => H Z - C * √τ) 0 0 ≤ 0 := by
    rw [t.mean_sub_mul C (fun Z _ => H Z) (fun _ τ => √τ)]
    linarith
  rw [h1]
  refine le_trans (t.mean_mono (fun Z τ _ => ?_) 0) h3
  rw [add_zero]
  have := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith : τ ≤ τ + W)) hC
  linarith

end UnknownHorizon
