/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.DefsPrices
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

/-!
# Polynomial potentials

The hypotheses of `expertPrice_le_of_potential` for the value of a polynomial with rational coefficients.
-/

open Finset

namespace HorizonPrices

/-- `f(y) = p(y)`, a polynomial with rational coefficients, satisfies the hypotheses of `expertPrice_le_of_potential` with the
rational numbers `R` and `P`, the first two inequalities being strict: `f` does not change when a constant is added to
its argument, and on the vectors with gaps at most `R`, `D²f(y)[1_A, 1_A] < Df(y)[y] - f(y)` for every set `A`,
`mean y - min y - P < f(y)`, and `∂_i f(y) > 1/k` where `y_i` is `R` above another coordinate. -/
def PolyPotential {k : ℕ} (p : MvPolynomial (Fin k) ℚ) (R P : ℚ) : Prop :=
  0 < R ∧
  (∀ (y : Fin k → ℝ) (c : ℝ), MvPolynomial.aeval (fun i => y i + c) p = MvPolynomial.aeval y p) ∧
  (∀ y : Fin k → ℝ, (∀ i j, y i - y j ≤ R) → ∀ A : Finset (Fin k),
    fderiv ℝ (fderiv ℝ fun x : Fin k → ℝ => MvPolynomial.aeval x p) y (fun i => if i ∈ A then 1 else 0)
        (fun i => if i ∈ A then 1 else 0)
      < fderiv ℝ (fun x : Fin k → ℝ => MvPolynomial.aeval x p) y y - MvPolynomial.aeval y p) ∧
  (∀ y : Fin k → ℝ, (∀ i j, y i - y j ≤ R) → ∀ i, (∑ j, y j) / k - y i - P < MvPolynomial.aeval y p) ∧
  ∀ y : Fin k → ℝ, (∀ i j, y i - y j ≤ R) → ∀ i j, y i - y j = R →
    1 / k < fderiv ℝ (fun x : Fin k → ℝ => MvPolynomial.aeval x p) y (Pi.single i 1)

end HorizonPrices
