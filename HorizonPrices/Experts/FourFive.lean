/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Flow.Cert4
public import HorizonPrices.Experts.Flow.Cert5
public import HorizonPrices.Experts.Flow.Sound
public import HorizonPrices.Experts.Price

@[expose] public section

/-!
# The prices of four and of five experts are above `0.99` and `1.065`

Two certificates accepted by the kernel (`Flow/Cert4.lean`, `Flow/Cert5.lean`), and
the soundness of the check (`Flow.bound_of_check`).
-/

open UnknownHorizon

namespace HorizonPrices

/-- An accepted certificate for `k` experts is a lower bound for their price. -/
theorem le_expertPrice_of_check {c : Flow.Cert} (h : c.check = true) {k : ℕ} (hk : c.M.length + 1 = k) (hk2 : 2 ≤ k)
    (hc : 0 < c.num) : (((c.num : ℝ) / 10 ^ 6 : ℝ) : EReal) ≤ expertPrice k :=
  le_expertPrice_of_trees hk2 (by positivity) fun _ hC hT => Flow.bound_of_check h hk hC hT

/-- **Four experts**: the price is above `0.99`. -/
theorem expertPrice_four_gt : ((99 / 100 : ℝ) : EReal) < expertPrice 4 := by
  refine lt_of_lt_of_le ?_ (le_expertPrice_of_check Flow.cert4_check rfl (by norm_num) (by decide))
  rw [EReal.coe_lt_coe_iff, show Flow.cert4.num = 990030 from rfl]
  norm_num

/-- **Five experts**: the price is above `1.065`. -/
theorem expertPrice_five_gt : ((1065 / 1000 : ℝ) : EReal) < expertPrice 5 := by
  refine lt_of_lt_of_le ?_ (le_expertPrice_of_check Flow.cert5_check rfl (by norm_num) (by decide))
  rw [EReal.coe_lt_coe_iff, show Flow.cert5.num = 1066018 from rfl]
  norm_num

end HorizonPrices
