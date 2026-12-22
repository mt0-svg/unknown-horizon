/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (i) for the places [1, 2] of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 37 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def step12Tree : Tree :=
  (.cut 0 3 1 1
  (.cut 1 3 1 1
   (.cut 2 3 1 1
    (.cut 0 3 1 2
     (.cut 1 3 1 2
      (.cut 0 3 1 4
       (.cut 1 3 1 4
        (.cut 0 3 1 8 (.cut 2 3 1 2 .leaf .leaf) (.cut 0 3 2 1 .leaf .leaf))
        (.cut 1 3 2 1 (.cut 1 3 1 2 (.cut 1 2 1 16 .leaf .leaf) (.cut 2 3 16 1 .leaf .leaf)) .leaf))
       .leaf)
      .leaf)
     (.cut 0 1 1 1 .leaf (.cut 0 3 2 1 .leaf (.cut 1 3 2 1 .leaf .leaf))))
    (.cut 0 2 1 2 .leaf .leaf))
   (.cut 1 2 1 1
    (.cut 0 2 1 2 (.cut 1 2 1 2 (.cut 2 3 2 1 .leaf (.cut 0 1 1 1 .leaf .leaf)) .leaf) .leaf)
    .leaf))
  (.cut 2 3 2 1
   (.cut 0 1 1 1
    .leaf
    (.cut 0 2 4 1
     .leaf
     (.cut 1 3 1 1 (.cut 0 3 2 1 (.cut 0 1 1 1 .leaf .leaf) (.cut 1 3 1 1 .leaf .leaf)) .leaf)))
   (.cut 0 2 1 1
    (.cut 1 2 1 1
     (.cut 1 2 1 2 (.cut 0 2 1 2 (.cut 2 3 4 1 .leaf (.cut 0 2 1 4 .leaf .leaf)) .leaf) .leaf)
     .leaf)
    .leaf)))

theorem step12_0 : chunk cert (.step [1, 2]) step12Tree 0 = true := by decide +kernel

theorem step12_1 : chunk cert (.step [1, 2]) step12Tree 1 = true := by decide +kernel

theorem step12_2 : chunk cert (.step [1, 2]) step12Tree 2 = true := by decide +kernel

theorem step12_3 : chunk cert (.step [1, 2]) step12Tree 3 = true := by decide +kernel

theorem step12_4 : chunk cert (.step [1, 2]) step12Tree 4 = true := by decide +kernel

theorem step12_5 : chunk cert (.step [1, 2]) step12Tree 5 = true := by decide +kernel

theorem step12_6 : chunk cert (.step [1, 2]) step12Tree 6 = true := by decide +kernel

theorem step12 : Checked cert (.step [1, 2]) :=
  ⟨step12Tree, 7, by decide +kernel, fun
    | 0, _ => step12_0
    | 1, _ => step12_1
    | 2, _ => step12_2
    | 3, _ => step12_3
    | 4, _ => step12_4
    | 5, _ => step12_5
    | 6, _ => step12_6
    | _ + 7, h => absurd h (by omega)⟩

end HorizonPrices.Four
