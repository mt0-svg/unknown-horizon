/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Sup.LowerPlane
public import UnknownHorizon.Sup.UpperL1

@[expose] public section

/-!
# The price of the plane with the sup norm

`Achieves` passes through a linear isometry, the planes `ℓ∞²` and `ℓ¹²`
are isometric, and the coordinate forms of `ℓ∞²` satisfy the hypothesis of the lower bound.
-/

open Real Finset

namespace UnknownHorizon

section Isometry

variable {X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X']

/-- An achieved constant passes to an isometric space. -/
theorem Achieves.of_isometry (e : X ≃ₗᵢ[ℝ] X') {C : ℝ} (h : Achieves X C) : Achieves X' C := by
  obtain ⟨x, hx, r, hr, hR⟩ := h
  -- the losses of `X'` seen on `X`
  set φ : StrongDual ℝ X' → StrongDual ℝ X := fun f =>
    f.comp (e.toContinuousLinearEquiv : X →L[ℝ] X') with hφ
  have hφn : ∀ f, ‖φ f‖ = ‖f‖ := fun f => ContinuousLinearMap.opNorm_comp_linearIsometryEquiv f e
  have hφs : ∀ (g : ℕ → StrongDual ℝ X') (T : ℕ),
      φ (∑ t ∈ range T, g t) = ∑ t ∈ range T, φ (g t) := fun g T => by
    ext z
    simp [hφ]
  refine ⟨fun t past => e (x t fun i => φ (past i)), fun t past => by
    rw [e.norm_map]; exact hx t _, r, hr, fun g hg T => ?_⟩
  have h1 := hR (fun t => φ (g t)) (fun t => by rw [hφn]; exact hg t) T
  refine le_trans (le_of_eq ?_) h1
  rw [regret, regret, ← hφs, hφn]
  rfl

theorem price_eq_of_isometry (e : X ≃ₗᵢ[ℝ] X') : price X = price X' := by
  have h : ∀ C : ℝ, Achieves X C ↔ Achieves X' C := fun C =>
    ⟨fun h => h.of_isometry e, fun h => h.of_isometry e.symm⟩
  simp only [price, h]

end Isometry

/-- `(x₀, x₁) ↦ ((x₀ + x₁) / 2, (x₀ - x₁) / 2)`. -/
noncomputable def planeEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] L1Space 2 where
  toFun x := WithLp.toLp 1 ![(x 0 + x 1) / 2, (x 0 - x 1) / 2]
  invFun y := ![y 0 + y 1, y 0 - y 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv y := by
    ext i
    fin_cases i <;> simp

theorem norm_planeEquiv (x : Fin 2 → ℝ) : ‖planeEquiv x‖ = ‖x‖ := by
  have h1 : ‖planeEquiv x‖ = |(x 0 + x 1) / 2| + |(x 0 - x 1) / 2| := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [planeEquiv, abs_div]
  have h2 : ‖x‖ = max |x 0| |x 1| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
      (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [h1, h2]
  rcases abs_cases (x 0) with a | a <;> rcases abs_cases (x 1) with b | b <;>
    rcases abs_cases ((x 0 + x 1) / 2) with p | p <;>
    rcases abs_cases ((x 0 - x 1) / 2) with q | q <;>
    rcases max_cases |x 0| |x 1| with m | m <;> linarith

/-- The isometry of the two planes. -/
noncomputable def planeIsometry : (Fin 2 → ℝ) ≃ₗᵢ[ℝ] L1Space 2 where
  toLinearEquiv := planeEquiv
  norm_map' := norm_planeEquiv

/-- The two planes are isometric. -/
theorem isometry_sup_l1 : Nonempty ((Fin 2 → ℝ) ≃ₗᵢ[ℝ] L1Space 2) := ⟨planeIsometry⟩

/-- The coordinate forms of the plane with the sup norm. -/
theorem norm_proj_add (a b : ℝ) :
    ‖a • (ContinuousLinearMap.proj 0 : StrongDual ℝ (Fin 2 → ℝ))
      + b • (ContinuousLinearMap.proj 1 : StrongDual ℝ (Fin 2 → ℝ))‖ = |a| + |b| := by
  set f : StrongDual ℝ (Fin 2 → ℝ) := a • (ContinuousLinearMap.proj 0 : StrongDual ℝ (Fin 2 → ℝ))
      + b • (ContinuousLinearMap.proj 1 : StrongDual ℝ (Fin 2 → ℝ)) with hf
  have hfx : ∀ x : Fin 2 → ℝ, f x = a * x 0 + b * x 1 := fun x => by simp [hf]
  refine le_antisymm (f.opNorm_le_bound (by positivity) fun x => ?_) ?_
  · rw [hfx, norm_eq_abs]
    have h0 : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := norm_le_pi_norm x 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  · set x : Fin 2 → ℝ := ![if 0 ≤ a then 1 else -1, if 0 ≤ b then 1 else -1] with hx
    have hx1 : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      fin_cases i
      · simp only [hx]; simp; split_ifs <;> simp
      · simp only [hx]; simp; split_ifs <;> simp
    have h1 : f x = |a| + |b| := by
      rw [hfx]
      simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with ha hb hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]; ring
      · rw [abs_of_nonneg ha, abs_of_neg (not_le.1 hb)]; ring
      · rw [abs_of_neg (not_le.1 ha), abs_of_nonneg hb]; ring
      · rw [abs_of_neg (not_le.1 ha), abs_of_neg (not_le.1 hb)]; ring
    rw [← h1]
    refine (le_abs_self _).trans ((f.le_opNorm x).trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) hx1

/-- The price of the plane with the norm `|x₁| + |x₂|` is `λ(1)`. -/
theorem price_l1_plane : price (L1Space 2) = (lam 1 : EReal) := by
  refine le_antisymm ?_ ?_
  · have h := price_l1_le 2
    norm_num at h
    exact h
  · rw [← price_eq_of_isometry planeIsometry]
    exact lam_one_le_price _ _ _ norm_proj_add

/-- The price of the plane with the sup norm is `λ(1)`. -/
theorem price_sup_plane : price (Fin 2 → ℝ) = (lam 1 : EReal) := by
  rw [price_eq_of_isometry planeIsometry, price_l1_plane]

end UnknownHorizon
