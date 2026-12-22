/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Check

@[expose] public section

/-!
# The polynomial of the bound 99999/100000 for four experts

Written by `code/polynomial/src/lean.rs` from `code/polynomial/four.txt`.
-/

namespace HorizonPrices.Four

/-- Degree 16, `R = 5/3`. The integer at the places `c`, `b`, `a` is the coefficient of `p₂^a p₃^b p₄^c`. -/
def cert : Cert where
  d := 16
  rn := 5
  rd := 3
  pn := 99999
  pd := 100000
  s := 46
  C := [
    [[-29524908261630, 2559062637534, -77405480013, 82397432729, -13469602536, 538379146, -3475237, -360670, 28056],
      [-1071291527355, 199321379025, -38775793342, 3733729506, -455081142, 50865159, -1586155],
      [43504106805, -14350965689, 1468477552, -33972275, 5555114, -282924],
      [383413149, -357604283, 28037084, 1597728],
      [-192683300, 45009657, -1871656],
      [798906]],
    [[141469711131, -172179153070, 14432179975, 1377955661, -10547148, -2929294, -67834],
      [-35380365736, 12819300734, -1082895119, 7842623, -410239],
      [1622843756, -268332299, -4254214, -329223],
      [31109163, -5935254],
      [-1291975]],
    [[35567686591, -7354194947, 255644582, -12682122, 502356],
      [-205805332, 13423301, 1082980],
      [-6934774, 2731178]],
    [[180938313, -185012, 415903],
      [1025019]],
    [[-712287]]]

end HorizonPrices.Four
