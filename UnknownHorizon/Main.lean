/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Kummer
public import UnknownHorizon.Lower.Targets
public import UnknownHorizon.OneVar
public import UnknownHorizon.Price
public import UnknownHorizon.Upper.Hilbert
public import UnknownHorizon.Upper.Inner
public import UnknownHorizon.Upper.Smooth

@[expose] public section

/-!
# All the target statements

Imports every module that proves a theorem of `UnknownHorizon.Challenge`, and assembles the characterization of inner
product spaces.
-/

namespace UnknownHorizon

/-- **The price characterizes inner product spaces**, stated on the price `C(X)` with values in `[-∞, ∞]`. -/
theorem N1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    (gamma : EReal) ≤ price X ∧ (price X = (gamma : EReal) ↔ Parallelogram X) :=
  price_characterization (fun _ hC => N1_lower X hC) (N1_inner X) (N1_not_inner X)

end UnknownHorizon
