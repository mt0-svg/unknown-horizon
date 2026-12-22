/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (iii) of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 6 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def edgeTree : Tree :=
  (.cut 1 3 1 1
  (.cut 1 3 1 2 (.cut 2 3 1 1 .leaf .leaf) .leaf)
  (.cut 1 3 2 1 (.cut 1 3 1 2 .leaf .leaf) .leaf))

theorem edge_0 : chunk cert (.edge) edgeTree 0 = true := by decide +kernel

theorem edge : Checked cert (.edge) :=
  ⟨edgeTree, 1, by decide +kernel, fun
    | 0, _ => edge_0
    | _ + 1, h => absurd h (by omega)⟩

end HorizonPrices.Four
