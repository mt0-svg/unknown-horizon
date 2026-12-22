/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Upper.Smooth
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

/-!
# Norms given by an inner product

The parallelogram identity passes to the dual norm (`UnknownHorizon.Duality`), which is therefore
smooth with `D = 1`, and `smooth_achieves` gives the constant `γ`.
-/

open Real

namespace UnknownHorizon

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The parallelogram identity says that the norm comes from an inner product. -/
theorem parallelogram_iff_inner :
    Parallelogram X ↔
      ∃ B : LinearMap.BilinForm ℝ X, B.IsSymm ∧ ∀ x : X, B x x = ‖x‖ ^ 2 := by
  constructor
  · intro hX
    let _ : InnerProductSpace ℝ X := InnerProductSpace.ofNorm ℝ fun x y => by
      have := hX x y
      nlinarith
    exact ⟨innerₗ X, ⟨fun x y => by simp [real_inner_comm]⟩, fun x => by simp⟩
  · rintro ⟨B, -, hB⟩ x y
    rw [← hB, ← hB, ← hB, ← hB]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring

/-- `γ` is achieved when the norm comes from an inner product. -/
theorem N1_inner (hX : Parallelogram X) : Achieves X gamma := by
  have h := smooth_achieves (X := X) 1 fun S g => by
    have := dual_parallelogram_le (X := X) one_pos (fun x y => by rw [hX x y]; linarith) S g
    linarith
  rwa [sqrt_one, mul_one] at h

end UnknownHorizon
