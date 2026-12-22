/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.BodyEq
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The equality case in finite dimension: ellipsoids

Two closed convex sets with the same support function are equal.
-/

open Real Finset Filter
open scoped InnerProductSpace

namespace UnknownHorizon

/-- A positive semidefinite symmetric form in finite dimension is `‖T g‖²` for a surjective `T` onto some `ℝⁿ`. -/
theorem exists_euclid {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] (Q : LinearMap.BilinForm ℝ G)
    (hs : Q.IsSymm) (h0 : ∀ g, 0 ≤ Q g g) :
    ∃ (n : ℕ) (T : G →ₗ[ℝ] EuclideanSpace ℝ (Fin n)), Function.Surjective T ∧ ∀ g, ‖T g‖ ^ 2 = Q g g := by
  let cd : PreInnerProductSpace.Core ℝ G :=
    { inner := fun x y => Q x y
      conj_inner_symm := fun x y => hs.eq y x
      re_inner_nonneg := h0
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp }
  let _ : SeminormedAddCommGroup G := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ G _ _ _ cd
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore cd
  have hn : ∀ g : G, ‖g‖ ^ 2 = Q g g := fun g => by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  have hfin : FiniteDimensional ℝ (SeparationQuotient G) :=
    Module.Finite.of_surjective (SeparationQuotient.mkCLM ℝ G).toLinearMap SeparationQuotient.surjective_mk
  let e := (stdOrthonormalBasis ℝ (SeparationQuotient G)).repr
  refine ⟨_, e.toLinearEquiv.toLinearMap ∘ₗ (SeparationQuotient.mkCLM ℝ G).toLinearMap,
    e.surjective.comp SeparationQuotient.surjective_mk, fun g => ?_⟩
  have h1 : ‖e (SeparationQuotient.mk g)‖ = ‖g‖ := by rw [e.norm_map, SeparationQuotient.norm_mk]
  rw [← hn, ← h1]
  rfl

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In finite dimension a linear form on the dual is the value at a point. -/
theorem exists_eval [FiniteDimensional ℝ X] (φ : StrongDual ℝ X →ₗ[ℝ] ℝ) : ∃ c : X, ∀ f, φ f = f c := by
  refine ⟨(Module.evalEquiv ℝ X).symm (φ ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap), fun f => ?_⟩
  have h := Module.apply_evalEquiv_symm_apply ℝ X (f : X →ₗ[ℝ] ℝ)
    (φ ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap)
  have e : LinearMap.toContinuousLinearMap (f : X →ₗ[ℝ] ℝ) = f := by ext x; rfl
  have h2 : f ((Module.evalEquiv ℝ X).symm (φ ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap))
      = φ (LinearMap.toContinuousLinearMap (f : X →ₗ[ℝ] ℝ)) := h
  rw [h2, e]

theorem apply_le_supOn {K : Set X} (hb : BoundedOn (topDualPairing ℝ X) K) {y : X} (hy : y ∈ closure K)
    (f : StrongDual ℝ X) : f y ≤ supOn (topDualPairing ℝ X) K f :=
  closure_minimal (s := K) (t := {y | f y ≤ supOn (topDualPairing ℝ X) K f}) (fun _ hx => le_supOn hb hx f)
    (isClosed_le f.continuous continuous_const) hy

theorem infOn_le_apply {K : Set X} (hb : BoundedOn (topDualPairing ℝ X) K) {y : X} (hy : y ∈ closure K)
    (f : StrongDual ℝ X) : infOn (topDualPairing ℝ X) K f ≤ f y :=
  closure_minimal (s := K) (t := {y | infOn (topDualPairing ℝ X) K f ≤ f y}) (fun _ hx => infOn_le hb hx f)
    (isClosed_le continuous_const f.continuous) hy

/-- If `N²` is a quadratic form and the middle of the range is linear, the closure of `K` is an ellipsoid. -/
theorem isEllipsoid_of_quadratic [FiniteDimensional ℝ X] {K : Set X} (hc : Convex ℝ K)
    (hb : BoundedOn (topDualPairing ℝ X) K) (hne : K.Nonempty)
    (hO : ∃ ℓ : StrongDual ℝ X →ₗ[ℝ] ℝ, ∀ g, midRange (topDualPairing ℝ X) K g = ℓ g)
    (hQ : ∃ Q : LinearMap.BilinForm ℝ (StrongDual ℝ X), Q.IsSymm ∧
      ∀ g, Q g g = halfRange (topDualPairing ℝ X) K g ^ 2) : IsEllipsoid (closure K) := by
  obtain ⟨ℓ, hℓ⟩ := hO
  obtain ⟨Q, hQs, hQ⟩ := hQ
  obtain ⟨a, ha⟩ := exists_eval ℓ
  obtain ⟨n, T, hT, hTQ⟩ := exists_euclid Q hQs fun g => by rw [hQ]; positivity
  have hN : ∀ g, ‖T g‖ = halfRange (topDualPairing ℝ X) K g := fun g => by
    have h1 := hTQ g
    rw [hQ] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (halfRange_nonneg hne hb g) two_ne_zero).1 h1
  have hsup : ∀ g, supOn (topDualPairing ℝ X) K g = g a + ‖T g‖ := fun g => by
    rw [hN, ← ha, ← hℓ, midRange, halfRange]
    ring
  -- the linear part, dual to `T`
  let T' : Module.Dual ℝ X →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := T ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] X :=
    (Module.evalEquiv ℝ X).symm.toLinearMap ∘ₗ T'.dualMap ∘ₗ innerₗ (EuclideanSpace ℝ (Fin n))
  have hL : ∀ (f : StrongDual ℝ X) v, f (L v) = ⟪v, T f⟫_ℝ := fun f v => by
    have h := Module.apply_evalEquiv_symm_apply ℝ X (f : X →ₗ[ℝ] ℝ) (T'.dualMap (innerₗ (EuclideanSpace ℝ (Fin n)) v))
    have e : LinearMap.toContinuousLinearMap (f : X →ₗ[ℝ] ℝ) = f := by ext x; rfl
    have h2 : f (L v) = ⟪v, T (LinearMap.toContinuousLinearMap (f : X →ₗ[ℝ] ℝ))⟫_ℝ := h
    rw [h2, e]
  let A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] X := L.toAffineMap + AffineMap.const ℝ _ a
  have hA : ∀ v, A v = L v + a := fun v => rfl
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  have hS1 : Convex ℝ (A '' Metric.closedBall 0 1) := (convex_closedBall 0 1).affine_image A
  have hS2 : IsClosed (A '' Metric.closedBall 0 1) := ((isCompact_closedBall 0 1).image hAc).isClosed
  refine ⟨n, A, fun v w hvw => ?_, Set.Subset.antisymm ?_ ?_⟩
  · rw [hA, hA, add_left_inj] at hvw
    obtain ⟨f, hf⟩ := hT (v - w)
    have h1 := hL f (v - w)
    rw [map_sub, hvw, sub_self, map_zero, hf, real_inner_self_eq_norm_sq] at h1
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1.symm))
  · refine closure_minimal (fun x hx => ?_) hS2
    by_contra hxS
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hS1 hS2 hxS
    have h3 := h1 (A (‖T f‖⁻¹ • T f)) ⟨_, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one, rfl⟩
    have h4 := le_supOn hb hx f
    rw [hsup, topDualPairing_apply] at h4
    rw [hA, map_add, hL, real_inner_smul_left, real_inner_self_eq_norm_sq] at h3
    have h5 : ‖T f‖⁻¹ * ‖T f‖ ^ 2 = ‖T f‖ := by
      rcases eq_or_ne ‖T f‖ 0 with h0 | h0
      · rw [h0]; simp
      · field_simp
    rw [h5] at h3
    linarith
  · rintro _ ⟨v, hv, rfl⟩
    by_contra hxS
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hc.closure isClosed_closure hxS
    have h3 : supOn (topDualPairing ℝ X) K f ≤ u := supOn_le hne fun x hx => (h1 x (subset_closure hx)).le
    rw [hsup] at h3
    rw [hA, map_add, hL] at h2
    have h4 := real_inner_le_norm v (T f)
    have h5 : ‖v‖ * ‖T f‖ ≤ ‖T f‖ := mul_le_of_le_one_left (norm_nonneg _) (by simpa using hv)
    linarith

/-- The converse: the support function of an ellipsoid. -/
theorem quadratic_of_isEllipsoid {K : Set X} (hb : BoundedOn (topDualPairing ℝ X) K) (hne : K.Nonempty)
    (h : IsEllipsoid (closure K)) :
    (∃ ℓ : StrongDual ℝ X →ₗ[ℝ] ℝ, ∀ g, midRange (topDualPairing ℝ X) K g = ℓ g) ∧
      ∃ Q : LinearMap.BilinForm ℝ (StrongDual ℝ X), Q.IsSymm ∧
        ∀ g, Q g g = halfRange (topDualPairing ℝ X) K g ^ 2 := by
  obtain ⟨n, A, -, hA⟩ := h
  let w : StrongDual ℝ X → EuclideanSpace ℝ (Fin n) := fun g =>
    WithLp.toLp 2 fun i => g (A.linear (EuclideanSpace.single i 1))
  have hw : ∀ (g : StrongDual ℝ X) v, g (A v) = g (A 0) + ⟪w g, v⟫_ℝ := fun g v => by
    have e1 : A v = A.linear v + A 0 := by
      have := A.map_vadd 0 v
      simpa using this
    have e2 : g (A.linear v) = ⟪w g, v⟫_ℝ := by
      have e3 : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [e3]
      simp only [map_sum, map_smul, smul_eq_mul]
      simp [w, PiLp.inner_apply]
    rw [e1, map_add, e2, add_comm]
  have hsup : ∀ g, supOn (topDualPairing ℝ X) K g = g (A 0) + ‖w g‖ := fun g => by
    refine le_antisymm (supOn_le hne fun x hx => ?_) ?_
    · have hx' := subset_closure hx
      rw [hA] at hx'
      obtain ⟨v, hv, rfl⟩ := hx'
      rw [topDualPairing_apply, hw]
      have h4 := real_inner_le_norm (w g) v
      have h5 : ‖w g‖ * ‖v‖ ≤ ‖w g‖ := mul_le_of_le_one_right (norm_nonneg _) (by simpa using hv)
      linarith
    · have h1 : A (‖w g‖⁻¹ • w g) ∈ closure K := by
        rw [hA]
        exact ⟨_, by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
          exact inv_mul_le_one, rfl⟩
      have h2 := apply_le_supOn hb h1 g
      rw [hw, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
      have h5 : ‖w g‖⁻¹ * ‖w g‖ ^ 2 = ‖w g‖ := by
        rcases eq_or_ne ‖w g‖ 0 with h0 | h0
        · rw [h0]; simp
        · field_simp
      rwa [h5] at h2
  have hwn : ∀ g, w (-g) = -w g := fun g => by ext i; simp [w]
  have hinf : ∀ g, infOn (topDualPairing ℝ X) K g = g (A 0) - ‖w g‖ := fun g => by
    have h1 := infOn_neg hne hb (-g)
    rw [neg_neg, hsup, hwn, norm_neg] at h1
    rw [h1]
    rw [_root_.neg_apply]
    ring
  refine ⟨⟨(topDualPairing ℝ X).flip (A 0), fun g => ?_⟩,
    ⟨LinearMap.mk₂ ℝ (fun g g' : StrongDual ℝ X => ∑ i, g (A.linear (EuclideanSpace.single i 1))
      * g' (A.linear (EuclideanSpace.single i 1))) ?_ ?_ ?_ ?_, ⟨fun g g' => ?_⟩, fun g => ?_⟩⟩
  · rw [midRange, hsup, hinf, LinearMap.flip_apply, topDualPairing_apply]
    ring
  · intro g g' g''
    simp only [_root_.add_apply, add_mul, sum_add_distrib]
  · intro r g g'
    simp only [_root_.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  · intro g g' g''
    simp only [_root_.add_apply, mul_add, sum_add_distrib]
  · intro r g g'
    simp only [_root_.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · simp only [LinearMap.mk₂_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  · have e : halfRange (topDualPairing ℝ X) K g = ‖w g‖ := by
      rw [halfRange, hsup, hinf]
      ring
    rw [e, EuclideanSpace.real_norm_sq_eq]
    simp only [LinearMap.mk₂_apply]
    exact sum_congr rfl fun i _ => by simp [w, sq]

end Normed

/-- In finite dimension the price is `γ` if and only if the closure of `K` is an ellipsoid. -/
theorem K1_ellipsoid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
    (hc : Convex ℝ K) (hb : Bornology.IsBounded K) (hn : K.Nontrivial) :
    bodyPrice (topDualPairing ℝ X) K = (gamma : EReal) ↔ IsEllipsoid (closure K) := by
  obtain ⟨hb', hn'⟩ := normed_body hb hn
  rw [(K1 hc hb' hn').2]
  exact ⟨fun h => isEllipsoid_of_quadratic hc hb' hn.nonempty h.1 h.2,
    fun h => quadratic_of_isEllipsoid hb' hn.nonempty h⟩

/-- The price of a bounded convex set with at least two points is at least `γ`, in any normed space. -/
theorem bodyPrice_ge_gamma {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hc : Convex ℝ K)
    (hb : Bornology.IsBounded K) (hn : K.Nontrivial) : (gamma : EReal) ≤ bodyPrice (topDualPairing ℝ X) K :=
  (K1 hc (normed_body hb hn).1 (normed_body hb hn).2).1

end UnknownHorizon
