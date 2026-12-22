/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.BodyEq
public import UnknownHorizon.General.Simplex
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The price of a triangle

A simplex with vertices `p i` and the simplex of the experts have the same price: a point is a mean of the vertices, and
every vector of costs is, up to a constant, the values of a linear form at the vertices.
-/

-- the statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter

namespace UnknownHorizon

section Transfer

variable {G G' E E' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E] [AddCommGroup G'] [Module ℝ G']
  [AddCommGroup E'] [Module ℝ E'] {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {B' : G' →ₗ[ℝ] E' →ₗ[ℝ] ℝ} {K : Set E} {K' : Set E'}

/-- A learner in `K` gives one in `K'`: the loss `g` becomes `φ g`, with the same values up to a constant. -/
theorem BodyAchieves.transfer (hb : BoundedOn B K) (hb' : BoundedOn B' K') (hne' : K'.Nonempty) {φ : G' → G}
    {m : G' → ℝ} {pt : E → E'} (h1 : ∀ x ∈ K, pt x ∈ K' ∧ ∀ g, B (φ g) x = B' g (pt x) + m g)
    (h2 : ∀ x' ∈ K', ∃ x ∈ K, ∀ g, B (φ g) x = B' g x' + m g) {C : ℝ} (h : BodyAchieves B K C) :
    BodyAchieves B' K' C := by
  obtain ⟨x, hx, r, hr, hR⟩ := h
  have hne : K.Nonempty := ⟨_, (h2 _ hne'.some_mem).choose_spec.1⟩
  refine ⟨fun t past => pt (x t fun j => φ (past j)), fun t past => (h1 _ (hx t _)).1, r, hr, fun g hg T => ?_⟩
  refine le_trans ?_ (hR (fun t => φ (g t)) (fun t => (halfRange_le_iff hne hb _ _).2 fun y hy z hz => ?_) T)
  · have h3 : infOn B K (∑ t ∈ range T, φ (g t)) - ∑ t ∈ range T, m (g t) ≤ infOn B' K' (∑ t ∈ range T, g t) :=
      le_infOn hne' fun x' hx' => by
        obtain ⟨y, hy, h4⟩ := h2 x' hx'
        have h5 := infOn_le hb hy (∑ t ∈ range T, φ (g t))
        simp only [map_sum, LinearMap.sum_apply, h4, sum_add_distrib] at h5 ⊢
        linarith
    simp only [bodyRegret, (h1 _ (hx _ _)).2, sum_add_distrib]
    linarith
  · have h3 := (halfRange_le_iff hne' hb' (g t) 1).1 (hg t) _ (h1 y hy).1 _ (h1 z hz).1
    rw [(h1 y hy).2, (h1 z hz).2]
    linarith

end Transfer

section Hull

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

/-- The hull of the vertices is the set of their means. -/
theorem hull_eq (p : Fin k → X) :
    convexHull ℝ (Set.range p) = (Fintype.linearCombination ℝ p) '' stdSimplex ℝ (Fin k) := by
  rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
  congr 2
  funext i
  simp [Fintype.linearCombination_apply]

/-- Every vector of costs is given by a form at the vertices, up to a constant. -/
theorem exists_form [FiniteDimensional ℝ X] [NeZero k] {p : Fin k → X} (hp : AffineIndependent ℝ p) (v : Fin k → ℝ) :
    ∃ (g : StrongDual ℝ X) (m : ℝ), ∀ i, g (p i) = v i + m := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).1 hp
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr ℝ fun i => v i - v 0)
  refine ⟨LinearMap.toContinuousLinearMap g, g (p 0) - v 0, fun i => ?_⟩
  rw [LinearMap.coe_toContinuousLinearMap']
  rcases eq_or_ne i 0 with rfl | h
  · ring
  · have h1 := LinearMap.congr_fun hg (Module.Basis.span hli ⟨i, h⟩)
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h1
    simp only [vsub_eq_sub, map_sub] at h1
    linarith

/-- **A simplex has the price of the simplex of the experts.** -/
theorem hull_price [FiniteDimensional ℝ X] [NeZero k] {p : Fin k → X} (hp : AffineIndependent ℝ p) :
    bodyPrice (topDualPairing ℝ X) (convexHull ℝ (Set.range p)) = bodyPrice (costPairing k) (stdSimplex ℝ (Fin k)) := by
  set T := Fintype.linearCombination ℝ p with hT
  have hK := hull_eq p
  have hval : ∀ (g : StrongDual ℝ X) x, g (T x) = ∑ i, x i * g (p i) := fun g x => by
    simp [hT, Fintype.linearCombination_apply]
  have hb' : BoundedOn (costPairing k) (stdSimplex ℝ (Fin k)) := boundedOn_simplex
  have hb : BoundedOn (topDualPairing ℝ X) (convexHull ℝ (Set.range p)) := fun g => by
    obtain ⟨M, hM⟩ := hb' fun i => g (p i)
    refine ⟨M, fun y hy => ?_⟩
    rw [hK] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [topDualPairing_apply, hval]
    exact hM x hx
  have hne' : (stdSimplex ℝ (Fin k)).Nonempty := ⟨_, single_mem_simplex 0⟩
  choose φ m hφ using exists_form hp
  have hφ' : ∀ v, ∀ x ∈ stdSimplex ℝ (Fin k), topDualPairing ℝ X (φ v) (T x) = costPairing k v x + m v :=
    fun v x hx => by
      rw [topDualPairing_apply, hval]
      simp only [hφ, mul_add, sum_add_distrib, ← sum_mul, hx.2, one_mul]
      rfl
  have hco : ∀ y ∈ convexHull ℝ (Set.range p), ∃ x ∈ stdSimplex ℝ (Fin k), T x = y := fun y hy => by
    rwa [hK] at hy
  choose! pt hpt hTpt using hco
  have key : ∀ C, BodyAchieves (topDualPairing ℝ X) (convexHull ℝ (Set.range p)) C
      ↔ BodyAchieves (costPairing k) (stdSimplex ℝ (Fin k)) C := fun C => by
    constructor
    · refine BodyAchieves.transfer hb hb' hne' (φ := φ) (m := m) (pt := pt) (fun y hy => ⟨hpt y hy, fun v => ?_⟩)
        fun x hx => ⟨T x, by rw [hK]; exact ⟨x, hx, rfl⟩, fun v => hφ' v x hx⟩
      rw [← hφ' v _ (hpt y hy), hTpt y hy]
    · refine BodyAchieves.transfer hb' hb ⟨_, subset_convexHull ℝ _ ⟨0, rfl⟩⟩ (φ := fun g i => g (p i)) (m := fun _ => 0)
        (pt := T) (fun x hx => ⟨by rw [hK]; exact ⟨x, hx, rfl⟩, fun g => ?_⟩) fun y hy => ⟨pt y, hpt y hy, fun g => ?_⟩
      · rw [topDualPairing_apply, hval, add_zero]
        rfl
      · rw [topDualPairing_apply, add_zero, ← hTpt y hy, hval, hTpt y hy]
        rfl
  simp only [bodyPrice, key]

end Hull

/-- Three experts, with losses of half range at most `1`. -/
theorem three_experts_price : bodyPrice (costPairing 3) (stdSimplex ℝ (Fin 3)) = ((4 * gamma / 3 : ℝ) : EReal) := by
  set K := stdSimplex ℝ (Fin 3) with hK
  have hb : BoundedOn (costPairing 3) K := boundedOn_simplex
  have hγ := gamma_pos
  refine le_antisymm (iInf₂_le (4 * gamma / 3) ?_) ?_
  · obtain ⟨p, hp, hR⟩ := three_experts_upper
    set cost : (Fin 3 → ℝ) → Fin 3 → ℝ := fun g i => (g i - infOn (costPairing 3) K g) / 2 with hcost
    obtain ⟨r, hr, h1⟩ := exists_littleO (by positivity : 0 ≤ 4 * gamma / 3) (by positivity : 0 ≤ 8 * gamma ^ 2 / 9)
      (-(4 * c / 3))
    refine ⟨fun t past => p t fun j => cost (past j), fun t past => hp t _, r, hr, fun g hg T => ?_⟩
    have h2 := hR (fun t => cost (g t)) (fun t i => by
      have a1 := infOn_le hb (single_mem_simplex i) (g t)
      have a2 := le_supOn hb (single_mem_simplex i) (g t)
      have a3 := hg t
      rw [costPairing_single] at a1 a2
      rw [halfRange] at a3
      simp only [hcost]
      constructor <;> linarith) T
    rw [expertRegret_eq (B := costPairing 3) hp (x := fun t past => p t fun j => cost (past j)) (g := g)
      (ℓ := fun t => cost (g t)) (m := fun t => infOn (costPairing 3) K (g t)) two_pos (fun t => rfl)
      (fun t i => by rw [costPairing_single]; simp only [hcost]; ring)]
    have h3 := h1 T T (Nat.cast_nonneg T) le_rfl
    linarith
  · have hn : NotConst (costPairing 3) K := by
      refine ⟨Pi.single 0 1, _, single_mem_simplex 0, _, single_mem_simplex 1, ?_⟩
      rw [costPairing_single, costPairing_single]
      simp
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (bodyLower_le_price hb hn)
    have h1 := asymmetry_simplex (k := 3) (by norm_num)
    push_cast at h1
    refine le_trans ?_ (le_max_left _ _)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 + (3 - 2) / 3 ≤ 1 + asymmetry (costPairing 3) K) hγ.le
    linarith

/-- **The price of a triangle.** -/
theorem triangle_price {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (p : Fin 3 → X) (hp : AffineIndependent ℝ p) :
    bodyPrice (topDualPairing ℝ X) (convexHull ℝ (Set.range p)) = ((4 * gamma / 3 : ℝ) : EReal) :=
  (hull_price hp).trans three_experts_price

end UnknownHorizon
