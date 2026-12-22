/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Challenge.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section

/-!
# Definitions for the plane with the sup norm, for `ℓ¹` and for the experts
-/

open Real Finset

namespace UnknownHorizon

/-- `λ(a)`, the positive root of `y ∫_0^y exp(u²/2) du - exp(y²/2) = a`, for `a > -1` (existence and
uniqueness: `lam_unique`). `λ(0) = γ`. -/
noncomputable def lam (a : ℝ) : ℝ :=
  sInf {y : ℝ | 0 < y ∧ y * expInt y - exp (y ^ 2 / 2) = a}

/-- `ℝⁿ` with the norm `∑ |x_i|`. -/
abbrev L1Space (n : ℕ) : Type := PiLp 1 fun _ : Fin n => ℝ

/-- The constant of the logarithm in `l1_upper`, with `β = λ(n - 1)`:
`(n / I(β)) ((β + 1) exp((β + 1)² / 2) / 6 + β exp(β² / 2) / 2)`. -/
noncomputable def logConst (n : ℕ) : ℝ :=
  n / expInt (lam (n - 1)) *
    ((lam (n - 1) + 1) * exp ((lam (n - 1) + 1) ^ 2 / 2) / 6
      + lam (n - 1) * exp (lam (n - 1) ^ 2 / 2) / 2)

/-- The regret of a learner `p` against the best of `k` experts with costs `ℓ`:
`∑_{t < T} ∑_i p_{t,i} ℓ_{t,i} - min_i ∑_{t < T} ℓ_{t,i}`. The play `p_t` is a function of the past costs. -/
noncomputable def expertRegret {k : ℕ} (p : Learner (Fin k → ℝ) (Fin k → ℝ)) (ℓ : ℕ → Fin k → ℝ)
    (T : ℕ) : ℝ :=
  ∑ t ∈ range T, ∑ i, p t (fun j => ℓ j) i * ℓ t i - ⨅ i, ∑ t ∈ range T, ℓ t i

end UnknownHorizon
