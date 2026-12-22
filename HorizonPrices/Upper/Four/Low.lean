/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (ii) of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 9 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def lowTree : Tree :=
  (.cut 1 2 1 1
  .leaf
  (.cut 0 1 1 1
   (.cut 1 3 1 1
    .leaf
    (.cut 0 1 1 2
     (.cut 1 3 2 1 (.cut 1 3 1 2 .leaf .leaf) (.cut 0 1 1 4 .leaf (.cut 0 1 2 1 .leaf .leaf)))
     .leaf))
   .leaf))

theorem low_0 : chunk cert (.low) lowTree 0 = true := by decide +kernel

theorem low_1 : chunk cert (.low) lowTree 1 = true := by decide +kernel

theorem low : Checked cert (.low) :=
  ⟨lowTree, 2, by decide +kernel, fun
    | 0, _ => low_0
    | 1, _ => low_1
    | _ + 2, h => absurd h (by omega)⟩

end HorizonPrices.Four
