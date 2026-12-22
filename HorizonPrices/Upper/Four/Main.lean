/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Edge
public import HorizonPrices.Upper.Four.Low
public import HorizonPrices.Upper.Four.Step0
public import HorizonPrices.Upper.Four.Step01
public import HorizonPrices.Upper.Four.Step012
public import HorizonPrices.Upper.Four.Step02
public import HorizonPrices.Upper.Four.Step1
public import HorizonPrices.Upper.Four.Step12
public import HorizonPrices.Upper.Four.Step2
public import HorizonPrices.Upper.Four.StepNone
public import HorizonPrices.Upper.Four.Symm

@[expose] public section

/-!
# The price of four experts is below `1`

The certificate of `Cert.lean`, a polynomial of degree 16 with 64 integer coefficients, whose ten
conditions the kernel checks, and the soundness of the check (`Four.expertPrice_four_le`).
-/

open UnknownHorizon

namespace HorizonPrices

namespace Four

theorem accepted_cert : Accepted cert where
  d_pos := by decide
  rn_pos := by decide
  rd_pos := by decide
  pd_pos := by decide
  step := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨stepNone, step0, step1, step01, step2, step02, step12, step012⟩
  low := low
  edge := edge

end Four

/-- **Four experts**: the price is below `1`. -/
theorem expertPrice_four_lt_one : expertPrice 4 < 1 := by
  refine (Four.expertPrice_four_le Four.accepted_cert).trans_lt ?_
  rw [show Four.cert.pn = 99999 from rfl, show Four.cert.pd = 100000 from rfl, ← EReal.coe_one, EReal.coe_lt_coe_iff]
  norm_num

end HorizonPrices
