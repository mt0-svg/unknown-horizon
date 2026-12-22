/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Average
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-!
# The value of the trees: convexity, symmetry, and its slope at `0`

`V = homValue H N C` for a constant `C` that bounds the trees. `V(·, W)` is convex (`homValue_convex`) and invariant under
the symmetries of the gain (`homValue_map_le`). When it is least at `0`, a ray cannot leave `0` with a positive slope
(`slope_nonpos`), so `V(r u, 1) ≤ q m(r)` with `q = -V(0, 1)` on every ray (`chord_nonpos`).
-/

open Real Set UnknownHorizon

namespace HorizonPrices

/-- `m(r) ≤ -1 + (r²/2) exp(r²/2)` for `r ≥ 0`. -/
theorem m_le {r : ℝ} (hr : 0 ≤ r) : m r ≤ -1 + r ^ 2 / 2 * exp (r ^ 2 / 2) := by
  have h1 : ∀ x, 0 ≤ x → x ≤ r → expInt x ≤ x * exp (r ^ 2 / 2) := fun x hx hxr => by
    refine le_of_hasDerivAt_le (g' := fun _ => 1 * exp (r ^ 2 / 2)) hx hasDerivAt_expInt
      (fun y => (hasDerivAt_id y).mul_const _) (by simp) fun y hy hyx => ?_
    rw [one_mul]
    exact exp_le_exp.2 (by nlinarith)
  refine le_of_hasDerivAt_le (g := fun x => -1 + x ^ 2 / 2 * exp (r ^ 2 / 2)) (g' := fun x => x * exp (r ^ 2 / 2)) hr
    hasDerivAt_m (fun x => ?_) (by simp) fun x hx hxr => h1 x hx.le hxr.le
  have h2 := (((hasDerivAt_pow 2 x).div_const 2).mul_const (exp (r ^ 2 / 2))).const_add (-1)
  refine h2.congr_deriv ?_
  norm_num

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {H N : G → ℝ} {C : ℝ}

/-- The image of a tree by an additive map. -/
def mapTree (σ : G →+ G) : FairTree G → FairTree G
  | .leaf => .leaf
  | .node y p q => .node (σ y) (mapTree σ p) (mapTree σ q)

omit [Module ℝ G] in
theorem mean_mapTree (σ : G →+ G) (hN : ∀ y, N (σ y) = N y) (φ : G → ℝ → ℝ) (t : FairTree G) (S : G) (W : ℝ) :
    (mapTree σ t).mean N φ (σ S) W = t.mean N (fun Z τ => φ (σ Z) τ) S W := by
  induction t generalizing S W with
  | leaf => rfl
  | node y p q ihp ihq => simp only [mapTree, FairTree.mean_node, hN, ← map_add, ← map_sub, ihp, ihq]

section

variable (hG : Gain H N) (hC : 0 ≤ C) (hT : TreeBound H N C)
include hG hC hT

/-- The value is convex in the point. -/
theorem homValue_convex {W : ℝ} (hW : 0 ≤ W) : ConvexOn ℝ univ fun S => homValue H N C S W := by
  refine ⟨convex_univ, fun S _ S' _ a b ha hb hab => treeValue_le fun t ht => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (mean_le_treeValue hG (homBound hC hT) ht S hW) ha
  have h2 := mul_le_mul_of_nonneg_left (mean_le_treeValue hG (homBound hC hT) ht S' hW) hb
  refine le_trans ?_ (add_le_add h1 h2)
  have e : ∀ S, t.mean N (fun Z τ => H Z - C * √τ) S W = t.mean N (fun Z τ => H (Z + S) - C * √τ) 0 W := fun S => by
    have := t.mean_shift (N := N) (fun Z τ => H Z - C * √τ) 0 S W 0
    simpa using this
  rw [e, e S, e S', ← FairTree.mean_mul, ← FairTree.mean_mul, ← FairTree.mean_add]
  refine t.mean_mono (fun Z τ _ => ?_) 0
  have h3 := hG.add_le (a • (Z + S)) (b • (Z + S'))
  rw [hG.smul _ _ ha, hG.smul _ _ hb] at h3
  have h4 : a • (Z + S) + b • (Z + S') = Z + (a • S + b • S') := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rw [h4] at h3
  have h5 : a * (C * √τ) + b * (C * √τ) = C * √τ := by rw [← add_mul, hab, one_mul]
  linarith

/-- A symmetry of the gain does not decrease the value. -/
theorem homValue_map_le (σ : G →+ G) (hH : ∀ y, H (σ y) = H y) (hN : ∀ y, N (σ y) = N y) (S : G) {W : ℝ}
    (hW : 0 ≤ W) : homValue H N C S W ≤ homValue H N C (σ S) W := by
  refine treeValue_le fun t _ => ?_
  refine le_trans (le_of_eq ?_) (mean_le_treeValue hG (homBound hC hT) (mapTree σ t).all_true (σ S) hW)
  rw [mean_mapTree σ hN]
  simp only [hH]

/-- When the value is least at `0`, no ray leaves `0` with a positive slope: one step from `0`. -/
theorem slope_nonpos (hmin : ∀ S, homValue H N C 0 1 ≤ homValue H N C S 1) {u : G} (hu : N u = 1) {r δ : ℝ} (hr : 0 < r)
    (h : ∀ s, 0 ≤ s → s ≤ r → homValue H N C 0 1 + δ * s ≤ homValue H N C (s • u) 1) : δ ≤ 0 := by
  by_contra hδ
  push Not at hδ
  obtain ⟨q, hq⟩ : ∃ q, homValue H N C 0 1 = -q := ⟨_, (neg_neg _).symm⟩
  have hq0 : 0 ≤ q := by linarith [homValue_zero_nonpos hC hT]
  obtain ⟨t, ht0, htr, htq⟩ : ∃ t, 0 < t ∧ t ≤ r ∧ t * (q + 1) ≤ δ / 2 := by
    refine ⟨min r (δ / 2 / (q + 1)), lt_min hr (by positivity), min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hR : 0 < √(1 + t ^ 2) := by positivity
  have hR1 : 1 ≤ √(1 + t ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg t])
  have hR2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt (by positivity)
  have h1 := homValue_mean hG hC hT (.node (t • u) .leaf .leaf) 0 zero_le_one
  simp only [FairTree.mean_node, FairTree.mean_leaf, zero_add, zero_sub, hG.N_smul, hu, mul_one, sq_abs] at h1
  rw [homValue_eq hG hC hT (t • u) (by positivity), homValue_eq hG hC hT (-(t • u)) (by positivity), smul_smul, hq] at h1
  have h2 := h ((√(1 + t ^ 2))⁻¹ * t) (by positivity) ((mul_le_of_le_one_left ht0.le (inv_le_one_of_one_le₀ hR1)).trans htr)
  have h3 := hmin ((√(1 + t ^ 2))⁻¹ • -(t • u))
  rw [hq] at h2 h3
  have h4 := mul_le_mul_of_nonneg_left h2 hR.le
  have h5 := mul_le_mul_of_nonneg_left h3 hR.le
  have h6 : √(1 + t ^ 2) * (-q + δ * ((√(1 + t ^ 2))⁻¹ * t)) = -(q * √(1 + t ^ 2)) + δ * t := by field_simp
  rw [h6] at h4
  have h7 : √(1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by nlinarith
  have h8 := mul_le_mul_of_nonneg_left h7 hq0
  nlinarith

/-- When the value is least at `0`, the value on a ray is at most `q m(r)`, `q = -V(0, 1)`. -/
theorem chord_nonpos (hmin : ∀ S, homValue H N C 0 1 ≤ homValue H N C S 1) {u : G} (hu : N u = 1) {r δ : ℝ} (hr : 0 < r)
    (hr2 : r ^ 2 ≤ 2) (h : -homValue H N C 0 1 * m r + δ * r ≤ homValue H N C (r • u) 1) : δ ≤ 0 := by
  have hq0 := homValue_zero_nonpos hC hT
  refine slope_nonpos hG hC hT hmin hu hr fun s hs hsr => ?_
  have h1 := le_of_step (f := fun s => homValue H N C (s • u) 1 - s * 0) (α := 0) (β := r)
    (a := -homValue H N C 0 1) (b := δ) (a' := -1) (b' := 1) (continuous_ray hG hC hT u 0).continuousOn
    (fun s _ => stepAt_ray hG hC hT hu 0 s) (fun s hs => sub_m_pos hr2 hs.1 hs.2) (by simp) (by simpa using h) s
    ⟨hs, hsr⟩
  have h2 := neg_one_add_le_m s
  have h3 : -homValue H N C 0 1 * -1 ≤ -homValue H N C 0 1 * m s :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg s]) (by linarith)
  simp only [mul_zero, sub_zero] at h1
  linarith

/-- A lower bound of `q = -V(0, 1)` when some unit loss has a gain above `C / b`. -/
theorem le_neg_value (hmin : ∀ S, homValue H N C 0 1 ≤ homValue H N C S 1) {u : G} (hu : N u = 1) {b : ℝ} (hb : 0 < b)
    (hb2 : b ^ 2 ≤ 2) : b * H u - C ≤ -homValue H N C 0 1 := by
  have hq0 := homValue_zero_nonpos hC hT
  have h1 := le_homValue hG hC hT (b • u) zero_le_one
  rw [hG.smul b u hb.le, sqrt_one, mul_one] at h1
  have h2 := chord_nonpos hG hC hT hmin hu (δ := (b * H u - C - -homValue H N C 0 1 * m b) / b) hb hb2 (by
    rw [div_mul_cancel₀ _ hb.ne']
    linarith)
  rw [div_le_iff₀ hb, zero_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (m_lt_one hb.le hb2).le (by linarith : 0 ≤ -homValue H N C 0 1)
  linarith

end

end HorizonPrices
