/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.DefsGeneral

@[expose] public section

/-!
# Gains and means over finite dyadic trees

`Gain H N` is what the lower bounds use of a body: `H` is sublinear and nonnegative, and `H S + H (-S) = 2 N S`. For a
normed space both are the norm.
-/

open Real

namespace UnknownHorizon

variable {G : Type*} [AddCommGroup G]

/-- `H` is sublinear and nonnegative, with even part `N`. -/
structure Gain [Module ℝ G] (H N : G → ℝ) : Prop where
  add_le : ∀ S S', H (S + S') ≤ H S + H S'
  smul : ∀ (r : ℝ) (S : G), 0 ≤ r → H (r • S) = r * H S
  nonneg : ∀ S, 0 ≤ H S
  pair : ∀ S, H S + H (-S) = 2 * N S

namespace Gain

variable [Module ℝ G] {H N : G → ℝ} (h : Gain H N)
include h

theorem zero : H 0 = 0 := by simpa using h.smul 0 0 le_rfl

theorem N_zero : N 0 = 0 := by
  have := h.pair 0
  rw [neg_zero, h.zero] at this
  linarith

theorem N_neg (S : G) : N (-S) = N S := by
  have h1 := h.pair S
  have h2 := h.pair (-S)
  rw [neg_neg] at h2
  linarith

theorem N_nonneg (S : G) : 0 ≤ N S := by linarith [h.pair S, h.nonneg S, h.nonneg (-S)]

theorem N_smul (r : ℝ) (S : G) : N (r • S) = |r| * N S := by
  have key : ∀ r : ℝ, 0 ≤ r → N (r • S) = r * N S := fun r hr => by
    have h1 := h.pair (r • S)
    rw [← smul_neg, h.smul r S hr, h.smul r (-S) hr, ← mul_add, h.pair S] at h1
    linarith
  rcases le_total 0 r with hr | hr
  · rw [key r hr, abs_of_nonneg hr]
  · rw [← h.N_neg, ← neg_smul, key (-r) (by linarith), abs_of_nonpos hr]

theorem N_add_le (S S' : G) : N (S + S') ≤ N S + N S' := by
  have h1 := h.pair (S + S')
  rw [neg_add] at h1
  linarith [h.add_le S S', h.add_le (-S) (-S'), h.pair S, h.pair S']

theorem le_two (S : G) : H S ≤ 2 * N S := by linarith [h.pair S, h.nonneg (-S)]

theorem neg_le_two (S : G) : H (-S) ≤ 2 * N S := by linarith [h.pair S, h.nonneg S]

theorem le_add_sub (S S' : G) : H S ≤ H S' + H (S - S') := by
  have := h.add_le S' (S - S')
  rwa [add_sub_cancel] at this

/-- A step of size `1` exists, or `H` is odd. -/
theorem exists_unit {y : G} (hy : N y ≠ 0) : ∃ e : G, N e = 1 := by
  refine ⟨(N y)⁻¹ • y, ?_⟩
  rw [h.N_smul, abs_of_nonneg (inv_nonneg.2 (h.N_nonneg y)), inv_mul_cancel₀ hy]

end Gain

namespace FairTree

variable {N : G → ℝ}

@[simp] theorem mean_leaf (φ : G → ℝ → ℝ) (S : G) (V : ℝ) : (leaf : FairTree G).mean N φ S V = φ S V := rfl

@[simp] theorem mean_node (φ : G → ℝ → ℝ) (y : G) (p q : FairTree G) (S : G) (V : ℝ) :
    (node y p q).mean N φ S V
      = (p.mean N φ (S + y) (V + N y ^ 2) + q.mean N φ (S - y) (V + N y ^ 2)) / 2 := rfl

/-- The clock only grows, so the values of `φ` before the starting time do not count. -/
theorem mean_mono (t : FairTree G) {φ ψ : G → ℝ → ℝ} {V : ℝ} (h : ∀ Z τ, V ≤ τ → φ Z τ ≤ ψ Z τ) (S : G) :
    t.mean N φ S V ≤ t.mean N ψ S V := by
  induction t generalizing S V with
  | leaf => exact h S V le_rfl
  | node y p q ihp ihq =>
    have hV : V ≤ V + N y ^ 2 := by linarith [sq_nonneg (N y)]
    have h1 := ihp (fun Z τ hτ => h Z τ (hV.trans hτ)) (S + y)
    have h2 := ihq (fun Z τ hτ => h Z τ (hV.trans hτ)) (S - y)
    simp only [mean_node]
    linarith

theorem mean_congr (t : FairTree G) {φ ψ : G → ℝ → ℝ} {V : ℝ} (h : ∀ Z τ, V ≤ τ → φ Z τ = ψ Z τ) (S : G) :
    t.mean N φ S V = t.mean N ψ S V :=
  le_antisymm (t.mean_mono (fun Z τ hτ => (h Z τ hτ).le) S) (t.mean_mono (fun Z τ hτ => (h Z τ hτ).ge) S)

theorem mean_add (t : FairTree G) (φ ψ : G → ℝ → ℝ) (S : G) (V : ℝ) :
    t.mean N (fun Z τ => φ Z τ + ψ Z τ) S V = t.mean N φ S V + t.mean N ψ S V := by
  induction t generalizing S V with
  | leaf => rfl
  | node y p q ihp ihq => simp only [mean_node, ihp, ihq]; ring

theorem mean_mul (t : FairTree G) (a : ℝ) (φ : G → ℝ → ℝ) (S : G) (V : ℝ) :
    t.mean N (fun Z τ => a * φ Z τ) S V = a * t.mean N φ S V := by
  induction t generalizing S V with
  | leaf => rfl
  | node y p q ihp ihq => simp only [mean_node, ihp, ihq]; ring

@[simp] theorem mean_const (t : FairTree G) (a : ℝ) (S : G) (V : ℝ) : t.mean N (fun _ _ => a) S V = a := by
  induction t generalizing S V with
  | leaf => rfl
  | node y p q ihp ihq => simp only [mean_node, ihp, ihq]; ring

theorem mean_sub_mul (t : FairTree G) (a : ℝ) (φ ψ : G → ℝ → ℝ) (S : G) (V : ℝ) :
    t.mean N (fun Z τ => φ Z τ - a * ψ Z τ) S V = t.mean N φ S V - a * t.mean N ψ S V := by
  have h : (fun (Z : G) (τ : ℝ) => φ Z τ - a * ψ Z τ) = fun Z τ => φ Z τ + -a * ψ Z τ := by
    funext Z τ; ring
  rw [h, mean_add, mean_mul]
  ring

/-- The start moves to the leaves. -/
theorem mean_shift (t : FairTree G) (φ : G → ℝ → ℝ) (S a : G) (V b : ℝ) :
    t.mean N φ (S + a) (V + b) = t.mean N (fun Z τ => φ (Z + a) (τ + b)) S V := by
  induction t generalizing S V with
  | leaf => rfl
  | node y p q ihp ihq =>
    simp only [mean_node]
    rw [← ihp, ← ihq, add_right_comm S a y, add_right_comm V b, sub_add_eq_add_sub]

theorem mean_zero (t : FairTree G) (φ : G → ℝ → ℝ) (S : G) (V : ℝ) :
    t.mean N φ S V = t.mean N (fun Z τ => φ (Z + S) (τ + V)) 0 0 := by
  rw [← mean_shift, zero_add, zero_add]

/-- The mean of a linear form does not move. -/
theorem mean_linear [Module ℝ G] (t : FairTree G) (ℓ : G →ₗ[ℝ] ℝ) (S : G) (V : ℝ) :
    t.mean N (fun Z _ => ℓ Z) S V = ℓ S := by
  induction t generalizing S V with
  | leaf => rfl
  | node y p q ihp ihq => simp only [mean_node, ihp, ihq, map_add, map_sub]; ring

/-- All the steps multiplied by `r`. -/
def scale [Module ℝ G] (r : ℝ) : FairTree G → FairTree G
  | leaf => leaf
  | node y p q => node (r • y) (p.scale r) (q.scale r)

theorem mean_scale [Module ℝ G] (t : FairTree G) {r : ℝ} (hN : ∀ y, N (r • y) = |r| * N y)
    (φ : G → ℝ → ℝ) (S : G) (V : ℝ) :
    (t.scale r).mean N φ (r • S) (r ^ 2 * V) = t.mean N (fun Z τ => φ (r • Z) (r ^ 2 * τ)) S V := by
  induction t generalizing S V with
  | leaf => rfl
  | node y p q ihp ihq =>
    simp only [scale, mean_node]
    rw [← ihp, ← ihq, hN, mul_pow, sq_abs, ← mul_add, smul_add, smul_sub]

/-- Every step is in `P`. -/
def All (P : G → Prop) : FairTree G → Prop
  | leaf => True
  | node y p q => P y ∧ p.All P ∧ q.All P

omit [AddCommGroup G] in
theorem all_true (t : FairTree G) : t.All fun _ => True := by
  induction t with
  | leaf => trivial
  | node y p q ihp ihq => exact ⟨trivial, ihp, ihq⟩

/-- A bound of the distance from the start to the leaves. -/
noncomputable def reach (N : G → ℝ) : FairTree G → ℝ
  | leaf => 0
  | node y p q => N y + max (p.reach N) (q.reach N)

/-- `mean_mono`, knowing that the leaves are not too far. -/
theorem mean_mono_reach (hadd : ∀ S y, N (S + y) ≤ N S + N y) (hsub : ∀ S y, N (S - y) ≤ N S + N y)
    (t : FairTree G) {φ ψ : G → ℝ → ℝ} {V : ℝ} (S : G)
    (h : ∀ Z τ, V ≤ τ → N Z ≤ N S + t.reach N → φ Z τ ≤ ψ Z τ) : t.mean N φ S V ≤ t.mean N ψ S V := by
  induction t generalizing S V with
  | leaf => exact h S V le_rfl (by simp [reach])
  | node y p q ihp ihq =>
    have hV : V ≤ V + N y ^ 2 := by linarith [sq_nonneg (N y)]
    have m1 := le_max_left (p.reach N) (q.reach N)
    have m2 := le_max_right (p.reach N) (q.reach N)
    simp only [reach] at h
    have h1 := ihp (S + y) fun Z τ hτ hZ => h Z τ (hV.trans hτ) (by linarith [hadd S y])
    have h2 := ihq (S - y) fun Z τ hτ hZ => h Z τ (hV.trans hτ) (by linarith [hsub S y])
    simp only [mean_node]
    linarith

/-- The clock at the start does not count for a function of the final point. -/
theorem mean_clock (t : FairTree G) (φ : G → ℝ) (S : G) (V V' : ℝ) :
    t.mean N (fun Z _ => φ Z) S V = t.mean N (fun Z _ => φ Z) S V' := by
  induction t generalizing S V V' with
  | leaf => rfl
  | node y p q ihp ihq =>
    simp only [mean_node]
    rw [ihp _ _ (V' + N y ^ 2), ihq _ _ (V' + N y ^ 2)]

/-- The number of levels. -/
def depth : FairTree G → ℕ
  | leaf => 0
  | node _ p q => max p.depth q.depth + 1

end FairTree

end UnknownHorizon
