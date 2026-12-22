/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (i) for the empty set of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 1 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def stepNoneTree : Tree :=
  .leaf

theorem stepNone_0 : chunk cert (.step []) stepNoneTree 0 = true := by decide +kernel

theorem stepNone : Checked cert (.step []) :=
  ⟨stepNoneTree, 1, by decide +kernel, fun
    | 0, _ => stepNone_0
    | _ + 1, h => absurd h (by omega)⟩

end HorizonPrices.Four
