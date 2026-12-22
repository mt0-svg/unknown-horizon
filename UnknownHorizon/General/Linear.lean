/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Tree
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section

/-!
# Linear forms from the trees, bilinear forms from the parallelogram identity

`exists_linear`: if `E H(Z) ≤ (1 + β) E N(Z)` for every tree, then `H - N` is within `β N`
of a linear form (Hahn and Banach). `exists_bilin` is the theorem of Jordan and von Neumann for a seminorm.
-/

open Real

namespace UnknownHorizon

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {H N : G → ℝ}

/-- If `E H(Z) ≤ (1 + β) E N(Z)` for every tree, then `H - N` is within `β N` of a linear form. -/
theorem Gain.exists_linear (hG : Gain H N) {β : ℝ}
    (h : ∀ t : FairTree G, t.mean N (fun Z _ => H Z) 0 0 ≤ (1 + β) * t.mean N (fun Z _ => N Z) 0 0) :
    ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ S, |H S - N S - ℓ S| ≤ β * N S := by
  set f : G → ℝ := fun Z => (1 + β) * N Z - H Z with hf
  have mean_f : ∀ (t : FairTree G) S, t.mean N (fun Z _ => f Z) S 0
      = (1 + β) * t.mean N (fun Z _ => N Z) S 0 - t.mean N (fun Z _ => H Z) S 0 := fun t S => by
    have := t.mean_sub_mul (N := N) 1 (fun Z _ => (1 + β) * N Z) (fun Z _ => H Z) S 0
    simp only [one_mul] at this
    rw [hf, this, t.mean_mul (1 + β) (fun Z _ => N Z)]
  have h0 : ∀ t : FairTree G, 0 ≤ t.mean N (fun Z _ => f Z) 0 0 := fun t => by
    rw [mean_f]
    linarith [h t]
  have hsmul : ∀ (r : ℝ) S, 0 ≤ r → f (r • S) = r * f S := fun r S hr => by
    simp only [hf, hG.smul r S hr, hG.N_smul, abs_of_nonneg hr]
    ring
  set A : G → Set ℝ := fun z => {a | ∃ t : FairTree G, t.mean N (fun Z _ => f Z) z 0 = a} with hA
  have hne : ∀ z, (A z).Nonempty := fun z => ⟨_, .leaf, rfl⟩
  have hbd : ∀ z, BddBelow (A z) := fun z => by
    refine ⟨-f (-z), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := h0 (.node z t .leaf)
    simp only [FairTree.mean_node, FairTree.mean_leaf, zero_add, zero_sub] at h1
    rw [t.mean_clock f z _ 0] at h1
    linarith
  set P : G → ℝ := fun z => sInf (A z) with hP
  have P_le : ∀ (t : FairTree G) z, P z ≤ t.mean N (fun Z _ => f Z) z 0 := fun t z => csInf_le (hbd z) ⟨t, rfl⟩
  have le_P : ∀ z a, (∀ t : FairTree G, a ≤ t.mean N (fun Z _ => f Z) z 0) → a ≤ P z := fun z a h => by
    refine le_csInf (hne z) ?_
    rintro _ ⟨t, rfl⟩
    exact h t
  have P_smul_le : ∀ (r : ℝ), 0 < r → ∀ z, P (r • z) ≤ r * P z := fun r hr z => by
    rw [← div_le_iff₀' hr]
    refine le_P z _ fun t => ?_
    rw [div_le_iff₀' hr, ← t.mean_mul]
    refine (P_le (t.scale r) (r • z)).trans (le_of_eq ?_)
    have h1 := t.mean_scale (r := r) (fun y => hG.N_smul r y) (fun Z _ => f Z) z 0
    rw [mul_zero] at h1
    rw [h1]
    exact t.mean_congr (fun Z _ _ => hsmul r Z hr.le) z
  have P_smul : ∀ (r : ℝ), 0 < r → ∀ z, P (r • z) = r * P z := fun r hr z => by
    refine le_antisymm (P_smul_le r hr z) ?_
    have h1 := P_smul_le r⁻¹ (inv_pos.2 hr) (r • z)
    rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, le_inv_mul_iff₀ hr] at h1
  have P_add : ∀ x y, P (x + y) ≤ P x + P y := fun x y => by
    have h2 : ∀ z, P ((2 : ℝ) • z) = 2 * P z := P_smul 2 two_pos
    have h3 : 2 * P (x + y) - P ((2 : ℝ) • y) ≤ P ((2 : ℝ) • x) := by
      refine le_P _ _ fun t => ?_
      have h4 : 2 * P (x + y) - t.mean N (fun Z _ => f Z) ((2 : ℝ) • x) 0 ≤ P ((2 : ℝ) • y) := by
        refine le_P _ _ fun t' => ?_
        have h5 := P_le (.node (x - y) t t') (x + y)
        rw [FairTree.mean_node, show x + y + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel,
          show x + y - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel, t.mean_clock f _ _ 0, t'.mean_clock f _ _ 0] at h5
        linarith
      linarith
    rw [h2, h2] at h3
    linarith
  obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear (⟨⊥, 0⟩ : G →ₗ.[ℝ] ℝ) P (fun r hr x => P_smul r hr x) P_add
    (fun x => by
      have hx : (x : G) = 0 := (Submodule.mem_bot ℝ).1 x.2
      rw [hx]
      exact le_P 0 0 h0)
  refine ⟨-g, fun S => ?_⟩
  have h1 := (hg S).trans (P_le .leaf S)
  have h2 := (hg (-S)).trans (P_le .leaf (-S))
  simp only [FairTree.mean_leaf, hf, map_neg, hG.N_neg] at h1 h2
  have h3 := hG.pair S
  rw [LinearMap.neg_apply, abs_le]
  constructor <;> linarith

/-- Jordan and von Neumann, for the seminorm `N`. -/
theorem Gain.exists_bilin (hG : Gain H N)
    (h : ∀ x y : G, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * N x ^ 2 + 2 * N y ^ 2) :
    ∃ Q : LinearMap.BilinForm ℝ G, Q.IsSymm ∧ ∀ x, Q x x = N x ^ 2 := by
  set q : G → G → ℝ := fun x y => (N (x + y) ^ 2 - N (x - y) ^ 2) / 4 with hq
  have symm : ∀ x y, q x y = q y x := fun x y => by
    simp only [hq]
    rw [add_comm x y, ← hG.N_neg (x - y), neg_sub]
  have zero : ∀ y, q 0 y = 0 := fun y => by
    simp only [hq]
    rw [zero_add, zero_sub, hG.N_neg, sub_self, zero_div]
  have two : ∀ x x' y, q (x + x') ((2 : ℝ) • y) = 2 * (q x y + q x' y) := fun x x' y => by
    have h1 := h (x + y) (x' + y)
    have h2 := h (x - y) (x' - y)
    rw [show x + y + (x' + y) = x + x' + (2 : ℝ) • y by rw [two_smul]; abel,
      show x + y - (x' + y) = x - x' by abel] at h1
    rw [show x - y + (x' - y) = x + x' - (2 : ℝ) • y by rw [two_smul]; abel,
      show x - y - (x' - y) = x - x' by abel] at h2
    simp only [hq]
    linarith
  have add : ∀ x x' y, q (x + x') y = q x y + q x' y := fun x x' y => by
    have h1 := two x x' y
    have h2 := two (x + x') 0 y
    rw [add_zero, zero, add_zero] at h2
    linarith
  have cont : ∀ x y, Continuous fun r : ℝ => q (r • x) y := fun x y => by
    have hN : ∀ z : G, Continuous fun r : ℝ => N (r • x + z) := fun z => by
      refine (LipschitzWith.of_le_add_mul (Real.toNNReal (N x)) fun r r' => ?_).continuous
      rw [Real.coe_toNNReal _ (hG.N_nonneg x)]
      have h1 := hG.N_add_le (r' • x + z) ((r - r') • x)
      rw [show r' • x + z + (r - r') • x = r • x + z by rw [sub_smul]; abel, hG.N_smul] at h1
      rw [Real.dist_eq]
      linarith
    have h1 := hN y
    have h2 := hN (-y)
    simp only [← sub_eq_add_neg] at h2
    exact ((h1.pow 2).sub (h2.pow 2)).div_const 4
  have smul : ∀ (r : ℝ) x y, q (r • x) y = r * q x y := fun r x y => by
    let φ : ℝ →+ ℝ :=
      { toFun := fun r => q (r • x) y
        map_zero' := by rw [zero_smul, zero]
        map_add' := fun a b => by rw [add_smul, add] }
    have h1 := map_real_smul φ (cont x y) r 1
    simpa [φ] using h1
  refine ⟨LinearMap.mk₂ ℝ q add (fun r x y => by rw [smul, smul_eq_mul]) (fun x y y' => ?_) (fun r x y => ?_),
    ⟨fun x y => ?_⟩, fun x => ?_⟩
  · rw [symm, add, symm y, symm y']
  · rw [symm, smul, symm y, smul_eq_mul]
  · simp only [LinearMap.mk₂_apply]
    exact symm x y
  · simp only [LinearMap.mk₂_apply, hq]
    rw [sub_self, hG.N_zero, ← two_smul ℝ x, hG.N_smul]
    norm_num
    ring

end UnknownHorizon
