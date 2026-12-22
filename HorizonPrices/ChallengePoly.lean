/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Challenge.DefsPoly

@[expose] public section

/-!
# The statements: polynomial potentials

The theorems of `config-poly.json`, each with a `sorry` proof, over a copy in `HorizonPrices/Challenge/` of the
definitions `HorizonPrices/Defs*.lean`, and over the definitions `UnknownHorizon/Defs*.lean`.
Comparator checks that `HorizonPrices.Solution` proves them. Nothing imports this module, and the warnings
`declaration uses sorry` are expected.
-/

open UnknownHorizon

namespace HorizonPrices

/-- Above the price of `k ≥ 2` experts, every rational number is the bound of a polynomial potential with rational
coefficients. -/
theorem exists_polyPotential {k : ℕ} (hk : 2 ≤ k) {P : ℚ} (h : expertPrice k < ((P : ℝ) : EReal)) :
    ∃ (p : MvPolynomial (Fin k) ℚ) (R : ℚ), PolyPotential p R P := sorry

/-- **Polynomials reach the price**: the price of `k ≥ 2` experts is the infimum of the bounds that polynomial potentials
with rational coefficients prove through `expertPrice_le_of_potential`. -/
theorem expertPrice_eq_iInf_polyPotential {k : ℕ} (hk : 2 ≤ k) :
    expertPrice k = ⨅ (p : MvPolynomial (Fin k) ℚ) (R : ℚ) (P : ℚ) (_ : PolyPotential p R P), ((P : ℝ) : EReal) := sorry

end HorizonPrices
