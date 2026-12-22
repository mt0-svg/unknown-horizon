/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (i) for the places [0, 1] of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 38 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def step01Tree : Tree :=
  (.cut 0 3 1 1
  (.cut 0 2 1 2
   (.cut 1 3 1 1
    (.cut 0 3 1 4
     (.cut 0 2 1 8
      (.cut 1 3 1 2 (.cut 1 3 1 4 (.cut 1 2 1 8 .leaf .leaf) .leaf) .leaf)
      (.cut 1 3 1 2
       (.cut 1 3 1 4 .leaf .leaf)
       (.cut 0 2 2 1 (.cut 0 1 1 16 .leaf .leaf) (.cut 1 2 16 1 .leaf .leaf))))
     (.cut 2 3 8 1
      (.cut 1 2 8 1
       (.cut 2 3 1 2
        (.cut 0 2 8 1 (.cut 0 2 1 2 .leaf .leaf) .leaf)
        (.cut 0 3 8 1 (.cut 0 3 1 2 .leaf .leaf) .leaf))
       .leaf)
      .leaf))
    (.cut 1 2 1 1 .leaf .leaf))
   (.cut 1 3 1 1
    (.cut 2 3 1 4
     (.cut 1 3 1 2
      (.cut 0 3 1 2
       (.cut 1 3 1 4
        (.cut 0 3 1 4 (.cut 2 3 1 8 (.cut 0 3 1 8 .leaf (.cut 0 3 2 1 .leaf .leaf)) .leaf) .leaf)
        .leaf)
       .leaf)
      .leaf)
     .leaf)
    .leaf))
  (.cut 0 2 1 1
   (.cut 0 2 1 2 (.cut 2 3 2 1 .leaf (.cut 1 2 1 1 .leaf .leaf)) .leaf)
   (.cut 0 2 2 1 (.cut 0 2 1 2 .leaf (.cut 0 2 2 1 .leaf .leaf)) .leaf)))

theorem step01_0 : chunk cert (.step [0, 1]) step01Tree 0 = true := by decide +kernel

theorem step01_1 : chunk cert (.step [0, 1]) step01Tree 1 = true := by decide +kernel

theorem step01_2 : chunk cert (.step [0, 1]) step01Tree 2 = true := by decide +kernel

theorem step01_3 : chunk cert (.step [0, 1]) step01Tree 3 = true := by decide +kernel

theorem step01_4 : chunk cert (.step [0, 1]) step01Tree 4 = true := by decide +kernel

theorem step01_5 : chunk cert (.step [0, 1]) step01Tree 5 = true := by decide +kernel

theorem step01_6 : chunk cert (.step [0, 1]) step01Tree 6 = true := by decide +kernel

theorem step01 : Checked cert (.step [0, 1]) :=
  ⟨step01Tree, 7, by decide +kernel, fun
    | 0, _ => step01_0
    | 1, _ => step01_1
    | 2, _ => step01_2
    | 3, _ => step01_3
    | 4, _ => step01_4
    | 5, _ => step01_5
    | 6, _ => step01_6
    | _ + 7, h => absurd h (by omega)⟩

end HorizonPrices.Four
