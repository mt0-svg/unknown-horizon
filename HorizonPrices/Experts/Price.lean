/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Simplex
public import UnknownHorizon.Prices

@[expose] public section

/-!
# From a bound on trees to the price of experts

If every constant that bounds the fair trees of `k` experts is at least `2 P`, then `P` is reached by the limsup of `Reg_T / √T`
against every learner, for costs in `[0, 1]`, and the price of `k` experts is at least `P`.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter UnknownHorizon

namespace HorizonPrices

/-- Against every learner, on one infinite sequence of costs in `[0, 1]`. -/
theorem experts_limsup_of_trees {k : ℕ} (hk : 2 ≤ k) {P : ℝ} (hP : 0 < P)
    (hT : ∀ C : ℝ, 0 ≤ C → TreeBound (expGain k) (expRange k) C → 2 * P ≤ C) (p : Learner (Fin k → ℝ) (Fin k → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) :
    ∃ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) ∧
      ((P : ℝ) : EReal) ≤ limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop := by
  have : NeZero k := ⟨by omega⟩
  set K := stdSimplex ℝ (Fin k) with hK
  have hb : BoundedOn (costPairing k) K := boundedOn_simplex
  have hn : NotConst (costPairing k) K := by
    have h2 : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin k)
    refine ⟨Pi.single i 1, _, single_mem_simplex i, _, single_mem_simplex j, ?_⟩
    rw [costPairing_single, costPairing_single, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
    exact one_ne_zero
  set cost : (Fin k → ℝ) → Fin k → ℝ := fun g i => (g i - infOn (costPairing k) K g) / 2 with hcost
  obtain ⟨g, hg, h⟩ := limsup_ge_of_noBound hb hn bary_mem
    (genLearner_body hb _ (x := fun t past => p t fun j => cost (past j)) fun t past => hp t _)
    (EReal.coe_pos.2 (mul_pos two_pos hP))
    (fun C h0 hC hT' => (EReal.coe_lt_coe_iff.1 hC).not_ge (hT C h0 hT')) (totalOf_body _ _)
  refine ⟨fun t => cost (g t), fun t i => ?_, ?_⟩
  · have h1 := infOn_le hb (single_mem_simplex i) (g t)
    have h2 := le_supOn hb (single_mem_simplex i) (g t)
    have h3 := hg t
    rw [costPairing_single] at h1 h2
    rw [halfRange] at h3
    simp only [hcost]
    constructor <;> linarith
  · have h1 : ∀ T : ℕ, expertRegret p (fun t => cost (g t)) T / √T
        = bodyRegret (costPairing k) K (fun t past => p t fun j => cost (past j)) g T / √T / 2 := fun T => by
      rw [expertRegret_eq (B := costPairing k) hp (x := fun t past => p t fun j => cost (past j)) (g := g)
        (ℓ := fun t => cost (g t)) (m := fun t => infOn (costPairing k) K (g t)) two_pos (fun t => rfl)
        (fun t i => by rw [costPairing_single]; simp only [hcost]; ring)]
      ring
    simp only [h1]
    refine le_trans (le_of_eq ?_) (le_limsup_half h)
    congr 1
    ring

/-- The price. -/
theorem le_expertPrice_of_trees {k : ℕ} (hk : 2 ≤ k) {P : ℝ} (hP : 0 < P)
    (hT : ∀ C : ℝ, 0 ≤ C → TreeBound (expGain k) (expRange k) C → 2 * P ≤ C) : ((P : ℝ) : EReal) ≤ expertPrice k := by
  refine le_iInf₂ fun C hC => ?_
  obtain ⟨p, hp, r, hr, h⟩ := hC
  obtain ⟨ℓ, hℓ, h1⟩ := experts_limsup_of_trees hk hP hT p hp
  exact h1.trans (limsup_le_of_littleO hr (h ℓ hℓ))

end HorizonPrices
