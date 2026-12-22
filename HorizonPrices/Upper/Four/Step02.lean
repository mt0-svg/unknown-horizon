/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cert

@[expose] public section

/-!
# Condition (i) for the places [0, 2] of the certificate for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.tree`: 28 pieces.
The proof is the evaluation of the check by the kernel.
-/

-- one evaluation after the other, for the memory
set_option Elab.async false

namespace HorizonPrices.Four

def step02Tree : Tree :=
  (.cut 0 3 1 1
  (.cut 2 3 1 1
   (.cut 1 3 1 1
    (.cut 0 3 1 2
     (.cut 1 3 1 2
      (.cut 0 3 1 4
       (.cut 1 3 1 4
        (.cut 2 3 1 2
         (.cut 0 3 1 8
          (.cut 1 2 1 2 .leaf (.cut 2 3 1 16 .leaf (.cut 1 3 4 1 .leaf (.cut 1 2 2 1 .leaf .leaf))))
          (.cut 0 3 2 1 .leaf .leaf))
         .leaf)
        .leaf)
       .leaf)
      .leaf)
     (.cut 0 2 1 1 .leaf .leaf))
    (.cut 0 2 1 1 .leaf .leaf))
   (.cut 0 2 1 2 (.cut 1 2 1 1 (.cut 1 2 1 2 .leaf .leaf) .leaf) .leaf))
  (.cut 2 3 2 1
   (.cut 0 2 4 1 .leaf .leaf)
   (.cut 0 2 1 1
    (.cut 1 2 1 1
     (.cut 0 2 1 2 (.cut 0 2 1 4 (.cut 1 2 1 2 (.cut 0 3 1 2 .leaf .leaf) .leaf) .leaf) .leaf)
     .leaf)
    .leaf)))

theorem step02_0 : chunk cert (.step [0, 2]) step02Tree 0 = true := by decide +kernel

theorem step02_1 : chunk cert (.step [0, 2]) step02Tree 1 = true := by decide +kernel

theorem step02_2 : chunk cert (.step [0, 2]) step02Tree 2 = true := by decide +kernel

theorem step02_3 : chunk cert (.step [0, 2]) step02Tree 3 = true := by decide +kernel

theorem step02_4 : chunk cert (.step [0, 2]) step02Tree 4 = true := by decide +kernel

theorem step02 : Checked cert (.step [0, 2]) :=
  ⟨step02Tree, 5, by decide +kernel, fun
    | 0, _ => step02_0
    | 1, _ => step02_1
    | 2, _ => step02_2
    | 3, _ => step02_3
    | 4, _ => step02_4
    | _ + 5, h => absurd h (by omega)⟩

end HorizonPrices.Four
