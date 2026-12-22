/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (i) for the places [1] of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 5 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def step1Tree : Tree :=
  (.cut 0 2 1 1 (.cut 1 2 1 1 (.cut 0 2 1 2 .leaf .leaf) .leaf) (.cut 0 3 1 1 .leaf .leaf))

theorem step1_0 : chunk cert (.step [1]) step1Tree 0 = true := by decide +kernel

theorem step1 : Checked cert (.step [1]) :=
  ⟨step1Tree, 1, by decide +kernel, fun
    | 0, _ => step1_0
    | _ + 1, h => absurd h (by omega)⟩

end HorizonPrices.Four
