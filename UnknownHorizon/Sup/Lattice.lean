/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Sup.LowerPlane
public import UnknownHorizon.Sup.Planes
public import UnknownHorizon.Sup.Sequence

@[expose] public section

/-!
# The lower bound on the lattice `ℤ²` with the norm `|P| + |Q|`

The vectors of norm `1` of this normed group are the four moves `(±1, 0)`, `(0, ±1)`, so an adversary
who plays on it uses four losses only. The lower bound for every causal learner of the lattice gives
the limsup form of the lower bound for the plane, with losses `± f₁`, `± f₂`.
-/

open Real Finset Filter

namespace UnknownHorizon

/-- `ℤ²` with the norm `|P| + |Q|`. -/
abbrev Lattice : Type := PiLp 1 fun _ : Fin 2 => ℤ

theorem lattice_norm (y : Lattice) : ‖y‖ = |(y 0 : ℝ)| + |(y 1 : ℝ)| := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Int.norm_eq_abs, Int.norm_eq_abs]

theorem int_unit {p q : ℤ} (h : |p| + |q| = 1) :
    (p = 1 ∧ q = 0) ∨ (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = -1) := by
  rcases abs_cases p with a | a <;> rcases abs_cases q with b | b <;> omega

/-- The four moves. -/
theorem lattice_unit {y : Lattice} (hy : ‖y‖ = 1) :
    (y 0 = 1 ∧ y 1 = 0) ∨ (y 0 = -1 ∧ y 1 = 0) ∨ (y 0 = 0 ∧ y 1 = 1) ∨ (y 0 = 0 ∧ y 1 = -1) := by
  rw [lattice_norm] at hy
  exact int_unit (by exact_mod_cast hy)

/-- The two generators. -/
noncomputable def gen (i : Fin 2) : Lattice := WithLp.toLp 1 (Pi.single i 1)

theorem norm_gen_add (a b : ℤ) : ‖a • gen 0 + b • gen 1‖ = |(a : ℝ)| + |(b : ℝ)| := by
  rw [lattice_norm]
  simp [gen]

/-- Finite sequences: for `C < λ(1)` and every `K` the regret can be made larger than `C √T + K`. -/
theorem lattice_finite (F : ℕ → (ℕ → Lattice) → Lattice → ℝ) (hF : Causal F) (C : ℝ)
    (hC : C < lam 1) (K : ℝ) :
    ∃ (T : ℕ) (g : ℕ → Lattice), (∀ t, ‖g t‖ = 1) ∧ C * √T + K < gain F norm g T := by
  by_contra hcon
  push Not at hcon
  have he : ‖gen 0‖ = 1 := by simpa using norm_gen_add 1 0
  refine (isValue_value (C := max C 0) (K := K) fun W a hW ha => ?_).false_of_plane norm_gen_add
    (le_max_right _ _) (max_lt hC lam_one_pos)
  obtain ⟨T, g, hg, h1⟩ := ha.exists_losses he F hF
  have h2 := hcon T g hg
  rw [zero_add] at h1
  rw [gain] at h2
  have h3 : C * √(T : ℝ) ≤ max C 0 * √(T : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)
  have h4 : max C 0 * √(T : ℝ) ≤ max C 0 * √(W + T) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (le_max_right _ _)
  linarith

/-- One infinite sequence of the four moves against a causal learner of the lattice. -/
theorem lattice_sequence {F : ℕ → (ℕ → Lattice) → Lattice → ℝ} (hF : Causal F) :
    ∃ g : ℕ → Lattice, (∀ t, ‖g t‖ = 1) ∧
      ∀ C, C < lam 1 → ∃ᶠ T : ℕ in atTop, C * √T < gain F norm g T := by
  have he : ‖gen 0‖ = 1 := by simpa using norm_gen_add 1 0
  refine exists_sequence_of (E := {y : Lattice | ‖y‖ = 1}) ⟨gen 0, he⟩ lam_one_pos
    (gain_congr hF norm) fun C hC h n g hg => ?_
  refine extension_of (L := 1) zero_le_one (by simp) (fun s s' => ?_) lattice_finite hF hC h n g hg
  have := norm_sub_le (s + s') s
  rw [add_sub_cancel_left] at this
  linarith

section Plane

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The lattice in the dual. -/
noncomputable def toDual (f₁ f₂ : StrongDual ℝ X) : Lattice →+ StrongDual ℝ X where
  toFun y := y 0 • f₁ + y 1 • f₂
  map_zero' := by simp
  map_add' y y' := by simp only [PiLp.add_apply]; module

theorem norm_toDual {f₁ f₂ : StrongDual ℝ X} (hf : ∀ a b : ℝ, ‖a • f₁ + b • f₂‖ = |a| + |b|)
    (y : Lattice) : ‖toDual f₁ f₂ y‖ = ‖y‖ := by
  have h : ∀ a b : ℤ, a • f₁ + b • f₂ = (a : ℝ) • f₁ + (b : ℝ) • f₂ := fun a b => by
    rw [Int.cast_smul_eq_zsmul ℝ a f₁, Int.cast_smul_eq_zsmul ℝ b f₂]
  have e : toDual f₁ f₂ y = ((y 0 : ℤ) : ℝ) • f₁ + ((y 1 : ℤ) : ℝ) • f₂ := h _ _
  rw [e, hf, lattice_norm]

end Plane

/-- The lower bound for one learner and one infinite sequence, when the dual contains the plane spanned
by `f₁` and `f₂` with `‖a f₁ + b f₂‖ = |a| + |b|`: the losses are `± f₁` and `± f₂`. -/
theorem lam_one_le_limsup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f₁ f₂ : StrongDual ℝ X) (hf : ∀ a b : ℝ, ‖a • f₁ + b • f₂‖ = |a| + |b|)
    (x : Learner (StrongDual ℝ X) X) (hx : x.InBall) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, g t = f₁ ∨ g t = -f₁ ∨ g t = f₂ ∨ g t = -f₂) ∧
      (lam 1 : EReal) ≤ limsup (fun T : ℕ => ((regret x g T / √T : ℝ) : EReal)) atTop := by
  have hF : Causal fun t (g : ℕ → Lattice) y => toDual f₁ f₂ y (x t fun i => toDual f₁ f₂ (g i)) :=
    ⟨fun t g g' h => by
      have : (fun i : Fin t => toDual f₁ f₂ (g i)) = fun i : Fin t => toDual f₁ f₂ (g' i) :=
        funext fun i => by rw [h i i.2]
      rw [this], fun t g y => by rw [map_neg]; rfl, fun t g y hy => by
        refine ((toDual f₁ f₂ y).le_opNorm _).trans ?_
        rw [norm_toDual hf, hy, one_mul]
        exact hx t _⟩
  obtain ⟨g, hg, h⟩ := lattice_sequence hF
  refine ⟨fun t => toDual f₁ f₂ (g t), fun t => ?_, le_limsup_div_sqrt fun C hC => ?_⟩
  · have e : toDual f₁ f₂ (g t) = g t 0 • f₁ + g t 1 • f₂ := rfl
    beta_reduce
    rw [e]
    rcases lattice_unit (hg t) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> simp
  · refine (h C hC).mono fun T hT => hT.trans_eq ?_
    rw [gain, regret, ← map_sum, norm_toDual hf]
    rfl

/-- The same for the plane with the sup norm. -/
theorem sup_plane_limsup (x : Learner (StrongDual ℝ (Fin 2 → ℝ)) (Fin 2 → ℝ)) (hx : x.InBall) :
    ∃ g : ℕ → StrongDual ℝ (Fin 2 → ℝ), (∀ t, ‖g t‖ = 1) ∧
      (lam 1 : EReal) ≤ limsup (fun T : ℕ => ((regret x g T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨g, hg, h⟩ := lam_one_le_limsup _ _ norm_proj_add x hx
  refine ⟨g, fun t => ?_, h⟩
  have h1 := norm_proj_add 1 0
  have h2 := norm_proj_add 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add, abs_one, abs_zero] at h1 h2
  rcases hg t with e | e | e | e <;> rw [e]
  · exact h1
  · rw [norm_neg]; exact h1
  · exact h2
  · rw [norm_neg]; exact h2

end UnknownHorizon
