/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (i) for the places [0] of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 50 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def step0Tree : Tree :=
  (.cut 0 1 1 1
  (.cut 1 3 1 1
   (.cut 0 3 1 2
    (.cut 0 1 1 2 (.cut 0 2 1 8 .leaf .leaf) (.cut 0 2 1 4 .leaf .leaf))
    (.cut 0 2 1 2
     (.cut 2 3 4 1
      (.cut 0 1 1 2 (.cut 1 3 2 1 .leaf (.cut 1 2 4 1 .leaf .leaf)) .leaf)
      (.cut 0 2 1 4 (.cut 1 3 4 1 .leaf .leaf) (.cut 0 1 1 2 (.cut 1 3 4 1 .leaf .leaf) .leaf)))
     (.cut 0 1 1 1 (.cut 1 2 2 1 .leaf (.cut 1 3 2 1 .leaf (.cut 0 1 1 2 .leaf .leaf))) .leaf)))
   (.cut 0 1 1 2
    (.cut 1 3 2 1 (.cut 1 3 1 2 .leaf (.cut 1 2 1 4 .leaf .leaf)) (.cut 1 2 1 1 .leaf .leaf))
    (.cut 0 2 1 2
     (.cut 0 2 1 4 .leaf (.cut 0 3 1 2 .leaf .leaf))
     (.cut 0 1 2 1
      (.cut 0 3 1 4 (.cut 2 3 1 2 .leaf .leaf) .leaf)
      (.cut 0 3 1 1 (.cut 2 3 1 2 (.cut 0 3 1 2 .leaf .leaf) .leaf) .leaf)))))
  (.cut 1 3 1 2
   (.cut 0 2 1 1 (.cut 0 2 1 2 (.cut 1 2 1 4 .leaf .leaf) .leaf) (.cut 0 3 1 1 .leaf .leaf))
   (.cut 0 1 2 1
    (.cut 0 2 1 4
     (.cut 2 3 4 1 .leaf (.cut 1 2 1 2 (.cut 0 2 1 8 (.cut 1 2 1 4 .leaf .leaf) .leaf) .leaf))
     .leaf)
    (.cut 0 2 1 1
     (.cut 1 2 1 4 (.cut 0 2 1 2 (.cut 2 3 4 1 .leaf (.cut 1 2 1 8 .leaf .leaf)) .leaf) .leaf)
     .leaf))))

theorem step0_0 : chunk cert (.step [0]) step0Tree 0 = true := by decide +kernel

theorem step0_1 : chunk cert (.step [0]) step0Tree 1 = true := by decide +kernel

theorem step0_2 : chunk cert (.step [0]) step0Tree 2 = true := by decide +kernel

theorem step0_3 : chunk cert (.step [0]) step0Tree 3 = true := by decide +kernel

theorem step0_4 : chunk cert (.step [0]) step0Tree 4 = true := by decide +kernel

theorem step0_5 : chunk cert (.step [0]) step0Tree 5 = true := by decide +kernel

theorem step0_6 : chunk cert (.step [0]) step0Tree 6 = true := by decide +kernel

theorem step0_7 : chunk cert (.step [0]) step0Tree 7 = true := by decide +kernel

theorem step0_8 : chunk cert (.step [0]) step0Tree 8 = true := by decide +kernel

theorem step0 : Checked cert (.step [0]) :=
  ⟨step0Tree, 9, by decide +kernel, fun
    | 0, _ => step0_0
    | 1, _ => step0_1
    | 2, _ => step0_2
    | 3, _ => step0_3
    | 4, _ => step0_4
    | 5, _ => step0_5
    | 6, _ => step0_6
    | 7, _ => step0_7
    | 8, _ => step0_8
    | _ + 9, h => absurd h (by omega)⟩

end HorizonPrices.Four
