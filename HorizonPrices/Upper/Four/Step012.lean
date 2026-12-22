/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (i) for the places [0, 1, 2] of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 7 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def step012Tree : Tree :=
  (.cut 0 2 1 1
  (.cut 0 3 1 2 (.cut 1 3 1 1 .leaf .leaf) .leaf)
  (.cut 0 3 1 1 (.cut 1 3 1 1 (.cut 2 3 1 2 .leaf .leaf) .leaf) .leaf))

theorem step012_0 : chunk cert (.step [0, 1, 2]) step012Tree 0 = true := by decide +kernel

theorem step012_1 : chunk cert (.step [0, 1, 2]) step012Tree 1 = true := by decide +kernel

theorem step012 : Checked cert (.step [0, 1, 2]) :=
  ⟨step012Tree, 2, by decide +kernel, fun
    | 0, _ => step012_0
    | 1, _ => step012_1
    | _ + 2, h => absurd h (by omega)⟩

end HorizonPrices.Four
