/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Lp.Ell
public import HorizonPrices.Lp.PowerMean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# A known horizon in `ℓ_p`, `1 < p ≤ 2`

With `D = 1/(p - 1)`, the learner that knows `T` has the potential `√(‖S‖² + D (T - t))`
(`known_upper`). Against every learner the losses `± σ S / ‖S‖`, with a new sign `σ` in each round, give a sum of norm
`r_T`, `r_{t+1} = ((|r_t + 1|^q + |r_t - 1|^q) / 2)^(1/q)`, whatever the signs, and `r_T² ≥ D T - A (1 + log T)`.
-/

open Real Filter Topology UnknownHorizon
open scoped ENNReal

namespace HorizonPrices

/-! ## The learner -/

section Upper

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : ℝ}

theorem known_upper (hD1 : 1 ≤ D)
    (hD : ∀ S g : StrongDual ℝ X, ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * D * ‖g‖ ^ 2) (T : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ x : Learner (StrongDual ℝ X) X, x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ ≤ 1) → regret x g T ≤ √(D * T) + ε := by
  have hD0 : 0 ≤ D := by linarith
  set ε' := ε / (T + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  choose z hz hzg using fun S : StrongDual ℝ X => exists_point hD1 hD S hε0
  let A : StrongDual ℝ X → ℕ → ℝ := fun S t => ‖S‖ ^ 2 + D * ((T - t : ℕ) : ℝ)
  have hA : ∀ S t, ‖S‖ ≤ √(A S t) := fun S t => le_sqrt_of_sq_le (by
    have : 0 ≤ D * ((T - t : ℕ) : ℝ) := by positivity
    simp only [A]
    linarith)
  let play : StrongDual ℝ X → ℕ → X := fun S t => -(‖S‖ / √(A S t)) • z S
  refine ⟨fun t past => play (∑ i, past i) t, fun t past => ?_, fun g hg => ?_⟩
  · simp only [play]
    rw [norm_smul, norm_neg, norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (hA _ _) (sqrt_nonneg _))).trans (hz _)
  set S : ℕ → StrongDual ℝ X := fun t => ∑ i ∈ Finset.range t, g i with hS
  have hinv : ∀ t, t ≤ T →
      ∑ s ∈ Finset.range t, g s (play (S s) s) + √(A (S t) t) ≤ √(D * T) + t * ε' := by
    intro t
    induction t with
    | zero => intro _; simp [hS, A]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hzg (S t) (g t) (hg t)
      have eS : S (t + 1) = S t + g t := by simp only [hS, Finset.sum_range_succ]
      have eN : ((T - t : ℕ) : ℝ) = ((T - (t + 1) : ℕ) : ℝ) + 1 := by
        have : T - t = T - (t + 1) + 1 := by omega
        rw [this]
        push_cast
        ring
      have hn : ‖g t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hg t)
      have hAA : A (S (t + 1)) (t + 1) ≤ A (S t) t + 2 * (‖S t‖ * g t (z (S t))) + ε' := by
        simp only [A]
        rw [eS, eN]
        have := mul_le_mul_of_nonneg_left hn hD0
        linarith
      have hA1 : 1 ≤ A (S t) t := by
        simp only [A]
        rw [eN]
        have : 0 ≤ D * ((T - (t + 1) : ℕ) : ℝ) := by positivity
        linarith [sq_nonneg ‖S t‖]
      have hA0 : 0 ≤ A (S (t + 1)) (t + 1) := by simp only [A]; positivity
      set s := √(A (S t) t) with hs
      set s' := √(A (S (t + 1)) (t + 1)) with hs'
      have hs1 : 1 ≤ s := one_le_sqrt.2 hA1
      have es : s ^ 2 = A (S t) t := sq_sqrt (by linarith)
      have es' : s' ^ 2 = A (S (t + 1)) (t + 1) := sq_sqrt hA0
      rw [← es, ← es'] at hAA
      have e : g t (play (S t) t) = -(‖S t‖ * g t (z (S t))) / s := by
        simp only [play]
        rw [map_smul, smul_eq_mul, ← hs]
        ring
      have h3 : g t (play (S t) t) + s' ≤ s + ε' := by
        have hs0 : 0 < s := by linarith
        rw [e, div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
        have h4 := mul_le_mul_of_nonneg_left hs1 hε0.le
        linarith [sq_nonneg (s' - s)]
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have h1 := hinv T le_rfl
  have e1 : √(A (S T) T) = ‖S T‖ := by
    simp only [A]
    rw [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, sqrt_sq (norm_nonneg _)]
  have e2 : regret (fun t past => play (∑ i, past i) t) g T
      = ∑ s ∈ Finset.range T, g s (play (S s) s) + ‖S T‖ := by
    rw [regret]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hS]
    rw [Fin.sum_univ_eq_sum_range (fun i => g i)]
  have h2 : T * ε' ≤ ε := by
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  rw [e1] at h1
  rw [e2]
  linarith

end Upper

/-- The dual of `ℓ_p` satisfies the inequality of order two with `D = 1/(p - 1)`. -/
theorem ell_dual_sq {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p.toReal) (h2 : p.toReal ≤ 2) (S g : StrongDual ℝ (Ell p)) :
    ‖S + g‖ ^ 2 + ‖S - g‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * (1 / (p.toReal - 1)) * ‖g‖ ^ 2 := by
  have hp : 0 < p.toReal - 1 := by linarith
  have h3 : 1 ≤ 1 / (p.toReal - 1) := (one_le_div hp).2 (by linarith)
  set q := 1 / (p.toReal - 1) + 1 with hq
  have hq1 : q - 1 = 1 / (p.toReal - 1) := by rw [hq]; ring
  have h4 := (sq_mean_le (by linarith : 2 ≤ q) (norm_nonneg (S + g)) (norm_nonneg (S - g))).trans
    (dual_q h1 (by linarith) (by rw [hq1, mul_one_div_cancel hp.ne']) (ell_C h1 h2) S g)
  rw [hq1] at h4
  linarith

theorem ell_known_upper {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Learner (StrongDual ℝ (Ell p)) (Ell p), x.InBall ∧
      ∀ g : ℕ → StrongDual ℝ (Ell p), (∀ t, ‖g t‖ ≤ 1) →
        regret x g T ≤ √(1 / (p.toReal - 1) * T) + ε := by
  obtain ⟨h1', h2'⟩ := toReal_mem h1 h2
  exact known_upper ((one_le_div (by linarith)).2 (by linarith)) (ell_dual_sq h1' h2') T hε

/-! ## The mean of order `q` from below -/

/-- `((1 + u)^q + (1 - u)^q) / 2` against its expansion, with an error in `u⁴`. -/
theorem two_point_low {q u : ℝ} (hq : 2 ≤ q) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 + q * (q - 1) / 2 * u ^ 2 - q * (q - 1) ^ 2 * u ^ 4 ≤ ((1 + u) ^ q + (1 - u) ^ q) / 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have dplus : ∀ (r : ℝ) {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun u : ℝ => (1 + u) ^ r) (r * (1 + u) ^ (r - 1)) u := fun r u hu => by
    refine (((hasDerivAt_id u).const_add 1).rpow_const (Or.inl ?_)).congr_deriv (by simp)
    simp only [id]
    linarith [hu.1]
  have dminus : ∀ (r : ℝ) {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt (fun u : ℝ => (1 - u) ^ r) (-(r * (1 - u) ^ (r - 1))) u := fun r u hu => by
    refine (((hasDerivAt_id u).const_sub 1).rpow_const (Or.inl ?_)).congr_deriv (by simp)
    simp only [id]
    linarith [hu.2]
  have cplus : ∀ {r : ℝ}, 0 ≤ r → ContinuousOn (fun u : ℝ => (1 + u) ^ r) (Set.Icc 0 1) := fun {r} hr =>
    ((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hr).continuousOn
  have cminus : ∀ {r : ℝ}, 0 ≤ r → ContinuousOn (fun u : ℝ => (1 - u) ^ r) (Set.Icc 0 1) := fun {r} hr =>
    ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hr).continuousOn
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  -- the first derivative is nonnegative
  have hH : MonotoneOn (fun u : ℝ => (1 + u) ^ (q - 1) - (1 - u) ^ (q - 1)
      + (8 * (q - 1) ^ 2 * u ^ 3 - 2 * (q - 1) * u)) (Set.Icc 0 1) := by
    have hd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u : ℝ => (1 + u) ^ (q - 1) - (1 - u) ^ (q - 1)
        + (8 * (q - 1) ^ 2 * u ^ 3 - 2 * (q - 1) * u))
        ((q - 1) * (1 + u) ^ (q - 1 - 1) - -((q - 1) * (1 - u) ^ (q - 1 - 1))
          + (8 * (q - 1) ^ 2 * (3 * u ^ 2) - 2 * (q - 1) * 1)) u := fun u hu =>
      ((dplus (q - 1) hu).fun_sub (dminus (q - 1) hu)).fun_add
        ((((hasDerivAt_pow 3 u).congr_deriv (by norm_num)).const_mul (8 * (q - 1) ^ 2)).fun_sub
          ((hasDerivAt_id u).const_mul (2 * (q - 1))))
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (((cplus hq1.le).sub (cminus hq1.le)).add (by fun_prop)) ?_ fun u hu => ?_
    · rw [hint]
      exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
    · rw [hint] at hu
      rw [(hd u hu).deriv]
      have a0 : 0 < 1 + u := by linarith [hu.1]
      have b0 : 0 < 1 - u := by linarith [hu.2]
      have hv0 : 0 < 1 - u ^ 2 := by linarith [mul_pos a0 b0, (by ring : (1 + u) * (1 - u) = 1 - u ^ 2)]
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      set a := (1 + u) ^ (q - 1 - 1)
      set b := (1 - u) ^ (q - 1 - 1)
      have ha : 0 < a := rpow_pos_of_pos a0 _
      have hb : 0 < b := rpow_pos_of_pos b0 _
      -- the geometric mean
      set w := (1 - u ^ 2) ^ ((q - 2) / 2) with hw
      have hw0 : 0 < w := rpow_pos_of_pos hv0 _
      have hw2 : w ^ 2 = a * b := by
        rw [← mul_rpow a0.le b0.le, show (1 + u) * (1 - u) = 1 - u ^ 2 by ring, hw, ← rpow_natCast, ← rpow_mul hv0.le]
        congr 1
        push_cast
        ring
      have hab : 2 * w ≤ a + b := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, hw2]
        linarith [sq_nonneg (a - b)]
      have hwl : 1 - (q - 1) * u ^ 2 ≤ w := by
        rcases le_total ((q - 2) / 2) 1 with h | h
        · have h3 := rpow_le_rpow_of_exponent_ge hv0 (by linarith) h
          rw [rpow_one] at h3
          have h4 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ q - 1) hu2
          linarith
        · have h3 := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ -u ^ 2) h
          rw [← sub_eq_add_neg] at h3
          have h4 := mul_le_mul_of_nonneg_right (by linarith : (q - 2) / 2 ≤ q - 1) hu2
          linarith
      have h5 := mul_le_mul_of_nonneg_left (by linarith : 2 * (1 - (q - 1) * u ^ 2) ≤ a + b) hq1.le
      have h6 : 0 ≤ (q - 1) ^ 2 * u ^ 2 := by positivity
      linarith
  have hF : MonotoneOn (fun u : ℝ => ((1 + u) ^ q + (1 - u) ^ q) / 2
      + (q * (q - 1) ^ 2 * u ^ 4 - q * (q - 1) / 2 * u ^ 2)) (Set.Icc 0 1) := by
    have hd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u : ℝ => ((1 + u) ^ q + (1 - u) ^ q) / 2
        + (q * (q - 1) ^ 2 * u ^ 4 - q * (q - 1) / 2 * u ^ 2))
        ((q * (1 + u) ^ (q - 1) + -(q * (1 - u) ^ (q - 1))) / 2
          + (q * (q - 1) ^ 2 * (4 * u ^ 3) - q * (q - 1) / 2 * (2 * u))) u := fun u hu =>
      (((dplus q hu).fun_add (dminus q hu)).div_const 2).fun_add
        ((((hasDerivAt_pow 4 u).congr_deriv (by norm_num)).const_mul (q * (q - 1) ^ 2)).fun_sub
          (((hasDerivAt_pow 2 u).congr_deriv (by norm_num)).const_mul (q * (q - 1) / 2)))
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((((cplus hq0.le).add (cminus hq0.le)).div_const 2).add (by fun_prop)) ?_ fun u hu => ?_
    · rw [hint]
      exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
    · rw [hint] at hu
      rw [(hd u hu).deriv]
      have h3 := hH ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hu) hu.1.le
      simp only [add_zero, sub_zero, one_rpow, mul_zero, sub_self, zero_pow (three_ne_zero : (3 : ℕ) ≠ 0)] at h3
      have h4 := mul_nonneg (by linarith : 0 ≤ q / 2) h3
      linarith
  have h3 := hF ⟨le_rfl, zero_le_one⟩ hu hu.1
  simp only [add_zero, sub_zero, one_rpow, mul_zero, sub_self, zero_pow (two_ne_zero : (2 : ℕ) ≠ 0),
    zero_pow (four_ne_zero : (4 : ℕ) ≠ 0)] at h3
  linarith

/-- `(1 + x)^β ≥ 1 + β x - x²` for `x ≥ 0` and `0 ≤ β ≤ 1`. -/
theorem rpow_low {x β : ℝ} (hx : 0 ≤ x) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) : 1 + β * x - x ^ 2 ≤ (1 + x) ^ β := by
  have h0 : 0 < 1 + x := by linarith
  have hβ' : 0 ≤ 1 - β := by linarith
  have h1 := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ x) hβ' (by linarith)
  have h2 : (1 + x) ^ β * (1 + x) ^ (1 - β) = 1 + x := by rw [← rpow_add h0, add_sub_cancel, rpow_one]
  have h3 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg h0.le β)
  rw [h2] at h3
  refine le_of_mul_le_mul_right (le_trans ?_ h3) (by positivity : 0 < 1 + (1 - β) * x)
  have h4 : 0 ≤ (1 - β) * x ^ 3 := by positivity
  have h5 : 0 ≤ (1 - β * (1 - β)) * x ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg x)
    linarith [mul_le_of_le_one_left hβ' hβ1]
  linarith

theorem mean2_sq_one {q u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    mean2 q 1 u ^ 2 = (((1 + u) ^ q + (1 - u) ^ q) / 2) ^ (2 / q) := by
  have h1 : 0 ≤ 1 + u := by linarith [hu.1]
  have h2 : 0 ≤ 1 - u := by linarith [hu.2]
  rw [mean2, abs_of_nonneg h1, abs_of_nonneg h2, ← rpow_natCast, ← rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- The move adds at least `a²` to the square of the norm. -/
theorem add_sq_le_mean2 {q : ℝ} (hq : 2 ≤ q) (r a : ℝ) : r ^ 2 + a ^ 2 ≤ mean2 q r a ^ 2 := by
  have h := sq_mean_le hq (abs_nonneg (r + a)) (abs_nonneg (r - a))
  have e : mean2 q r a ^ 2 = ((|r + a| ^ q + |r - a| ^ q) / 2) ^ (2 / q) := by
    rw [mean2, ← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [e]
  rw [sq_abs, sq_abs] at h
  linarith

/-- The constant of the error. -/
noncomputable def lowConst (q : ℝ) : ℝ := q * (q - 1) ^ 2 + (q * (q - 1) / 2) ^ 2

theorem mean2_one_low {q u : ℝ} (hq : 2 ≤ q) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 + (q - 1) * u ^ 2 - lowConst q * u ^ 4 ≤ mean2 q 1 u ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q - 1 := by linarith
  set K := q * (q - 1) ^ 2 with hK
  set k := q * (q - 1) / 2 with hk
  have hK0 : 0 ≤ K := by positivity
  have hk0 : 0 ≤ k := by positivity
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hkk : 0 ≤ k ^ 2 * u ^ 4 := by positivity
  rcases le_total 0 (k * u ^ 2 - K * u ^ 4) with h | h
  · have h1 := two_point_low hq hu
    rw [← hk, ← hK] at h1
    have h2 := rpow_le_rpow (by linarith) (by linarith : 1 + (k * u ^ 2 - K * u ^ 4) ≤ ((1 + u) ^ q + (1 - u) ^ q) / 2)
      (by positivity : 0 ≤ 2 / q)
    have h3 := rpow_low h (by positivity : 0 ≤ 2 / q) ((div_le_one hq0).2 hq)
    rw [mean2_sq_one hu]
    refine le_trans ?_ (h3.trans h2)
    have e1 : 2 / q * (k * u ^ 2 - K * u ^ 4) = (q - 1) * u ^ 2 - 2 / q * (K * u ^ 4) := by
      rw [hk]
      field_simp
    have h4 : 2 / q * (K * u ^ 4) ≤ 1 * (K * u ^ 4) :=
      mul_le_mul_of_nonneg_right ((div_le_one hq0).2 hq) (by positivity)
    have h5 : (k * u ^ 2 - K * u ^ 4) ^ 2 ≤ (k * u ^ 2) ^ 2 :=
      pow_le_pow_left₀ h (by linarith [mul_nonneg hK0 hu4]) 2
    have e2 : (k * u ^ 2) ^ 2 = k ^ 2 * u ^ 4 := by ring
    have e3 : lowConst q = K + k ^ 2 := rfl
    rw [e1, e3]
    linarith
  · -- the error is larger than the gain
    have h1 := add_sq_le_mean2 hq 1 u
    have e3 : lowConst q = K + k ^ 2 := rfl
    have h2 : (q - 1) * u ^ 2 ≤ K * u ^ 4 := by
      have h3 : (q - 1) * u ^ 2 ≤ k * u ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
        rw [hk]
        have := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ q - 1)
        linarith
      linarith
    rw [e3]
    linarith [sq_nonneg u]

/-- One move from `r ≥ 1`. -/
theorem mean2_low {q r : ℝ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    r ^ 2 + (q - 1) - lowConst q / r ^ 2 ≤ mean2 q r 1 ^ 2 := by
  have hr0 : 0 < r := by linarith
  have h1 := mean2_one_low hq (u := 1 / r) ⟨by positivity, (div_le_one hr0).2 hr⟩
  have h2 := mean2_smul (q := q) (by linarith) hr0.le 1 (1 / r)
  rw [mul_one, mul_one_div_cancel hr0.ne'] at h2
  rw [h2, mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (sq_nonneg r))
  field_simp

/-! ## The norm of the sum -/

/-- The norm of the sum after `t` rounds. -/
noncomputable def radSeq (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => mean2 q (radSeq q t) 1

theorem radSeq_nonneg (q : ℝ) : ∀ t, 0 ≤ radSeq q t
  | 0 => le_rfl
  | _ + 1 => mean2_nonneg _ _ _

theorem le_radSeq_sq {q : ℝ} (hq : 2 ≤ q) (t : ℕ) : (t : ℝ) ≤ radSeq q t ^ 2 := by
  induction t with
  | zero => simp [radSeq]
  | succ t ih =>
    have h := add_sq_le_mean2 hq (radSeq q t) 1
    rw [radSeq]
    push_cast
    linarith

theorem lowConst_nonneg {q : ℝ} (hq : 2 ≤ q) : 0 ≤ lowConst q := by
  have : 0 ≤ q := by linarith
  unfold lowConst
  positivity

theorem radSeq_low {q : ℝ} (hq : 2 ≤ q) {T : ℕ} (hT : 1 ≤ T) :
    (q - 1) * T - (2 * lowConst q + (q - 1)) * (1 + log T) ≤ radSeq q T ^ 2 := by
  have hK := lowConst_nonneg hq
  induction T, hT using Nat.le_induction with
  | base =>
    have h := le_radSeq_sq hq 1
    simp only [Nat.cast_one, log_one] at h ⊢
    linarith
  | succ T hT ih =>
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h1 := le_radSeq_sq hq T
    have h2 : 1 ≤ radSeq q T := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (radSeq_nonneg q T) ?_
      rw [one_pow]
      linarith
    have h3 := mean2_low hq h2
    have h4 : lowConst q / radSeq q T ^ 2 ≤ lowConst q / T := div_le_div_of_nonneg_left hK hT0 h1
    have h5 : 1 / ((T : ℝ) + 1) ≤ log (T + 1) - log T := by
      rw [← log_div (by positivity) hT0.ne']
      have h6 := one_sub_inv_le_log_of_pos (by positivity : 0 < ((T : ℝ) + 1) / T)
      refine le_trans (le_of_eq ?_) h6
      rw [inv_div]
      field_simp
      ring
    have h6 : lowConst q / T ≤ 2 * lowConst q * (1 / ((T : ℝ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ hT0 (by positivity)]
      have := mul_le_mul_of_nonneg_left hT1 hK
      linarith
    have h7 : 0 ≤ log ((T : ℝ) + 1) - log T := le_trans (by positivity) h5
    have h8 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 2 * lowConst q)
    have h9 := mul_nonneg (by linarith : 0 ≤ q - 1) h7
    rw [radSeq]
    push_cast
    linarith

theorem radSeq_ge {q : ℝ} (hq : 2 ≤ q) {T : ℕ} (hT : 1 ≤ T) :
    √((q - 1) * T) - (2 * lowConst q + (q - 1)) * ((1 + log T) / √T) ≤ radSeq q T := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hK := lowConst_nonneg hq
  have h1 := radSeq_low hq hT
  set L := (2 * lowConst q + (q - 1)) * (1 + log T) with hL
  have hL0 : 0 ≤ L := mul_nonneg (by linarith) (by linarith [log_nonneg hT1])
  have hs : 0 < √(T : ℝ) := sqrt_pos.2 hT0
  have e : (2 * lowConst q + (q - 1)) * ((1 + log T) / √T) = L / √T := by rw [hL]; ring
  rw [e]
  set s := √((q - 1) * T) with hs'
  have hs2 : s ^ 2 = (q - 1) * T := sq_sqrt (mul_nonneg (by linarith) hT0.le)
  have hsT : √(T : ℝ) ≤ s := sqrt_le_sqrt (le_mul_of_one_le_left hT0.le (by linarith))
  rcases le_total (s - L / √T) 0 with h | h
  · exact h.trans (radSeq_nonneg q T)
  · refine le_of_pow_le_pow_left₀ two_ne_zero (radSeq_nonneg q T) (le_trans ?_ h1)
    have h2 : 0 ≤ L / √T := by positivity
    have h3 : (s - L / √T) ^ 2 ≤ (s - L / √T) * s := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) h
    have h4 : L ≤ L / √T * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      exact mul_le_mul_of_nonneg_left hsT hL0
    rw [← hs2]
    linarith

/-! ## The losses -/

/-- Losses on which a learner pays at least `0` in each round, and the norm of the sum is `r_T`. -/
theorem exists_known_losses {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℝ} (hq : 0 < q) {T : ℕ}
    (J : Cube T →ₗ[ℝ] StrongDual ℝ X) (hJ : ∀ f, ‖J f‖ = cubeNorm q f) (x : Learner (StrongDual ℝ X) X) :
    ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧ radSeq q T ≤ regret x g T := by
  have key : ∀ t, t ≤ T → ∃ g : ℕ → StrongDual ℝ X, (∀ t, ‖g t‖ = 1) ∧ ∃ f : Cube T, Before t f ∧
      ∑ s ∈ Finset.range t, g s = J f ∧ cubeNorm q f = radSeq q t ∧
      0 ≤ ∑ s ∈ Finset.range t, g s (x s fun i => g i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => J fun _ => 1, fun _ => ?_, fun _ => 0, before_const 0 0, ?_, ?_, ?_⟩
      · rw [hJ, cubeNorm_const hq, abs_one]
      · rw [Finset.sum_range_zero]
        exact (map_zero J).symm
      · rw [cubeNorm_const hq, abs_zero, radSeq]
      · simp
    | succ t ih =>
      intro ht
      obtain ⟨g, hg, f, hf, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨u, hu, b1, b2, n1, n2⟩ := exists_rad_step hq (by omega : t < T) hf 1
      -- the sign for which the learner pays
      obtain ⟨σ, hσ, hpay⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ (σ • J u) (x t fun i => g i) := by
        rcases le_total 0 (J u (x t fun i => g i)) with h | h
        · exact ⟨1, Or.inl rfl, by rwa [one_smul]⟩
        · refine ⟨-1, Or.inr rfl, ?_⟩
          change 0 ≤ (-1 : ℝ) * J u (x t fun i => g i)
          linarith
      set g' := Function.update g t (σ • J u) with hg'
      have old : ∀ s, s ≠ t → g' s = g s := fun s hs => Function.update_of_ne hs _ _
      have new : g' t = σ • J u := Function.update_self _ _ _
      have past : ∀ s, s ≤ t → (fun i : Fin s => g' i) = fun i : Fin s => g i := fun s hs =>
        funext fun i => old _ (by have := i.2; omega)
      have hsum : ∑ s ∈ Finset.range t, g' s = J f := by
        rw [← h1]
        exact Finset.sum_congr rfl fun s hs => old s (Finset.mem_range.1 hs).ne
      refine ⟨g', fun s => ?_, f + σ • u, ?_, ?_, ?_, ?_⟩
      · rcases eq_or_ne s t with rfl | hs
        · have : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
          rw [new, norm_smul, Real.norm_eq_abs, this, one_mul, hJ, hu, abs_one]
        · rw [old s hs]; exact hg s
      · rcases hσ with h | h
        · rw [h, one_smul]; exact b1
        · rw [h, neg_one_smul, ← sub_eq_add_neg]; exact b2
      · rw [Finset.sum_range_succ, hsum, new, map_add, map_smul]
      · rw [radSeq, ← h2]
        rcases hσ with h | h
        · rw [h, one_smul]; exact n1
        · rw [h, neg_one_smul, ← sub_eq_add_neg]; exact n2
      · rw [Finset.sum_range_succ, new, past t le_rfl]
        refine add_nonneg (h3.trans (le_of_eq (Finset.sum_congr rfl fun s hs => ?_))) hpay
        have hs' := Finset.mem_range.1 hs
        rw [old s hs'.ne, past s hs'.le]
  obtain ⟨g, hg, f, -, h1, h2, h3⟩ := key T le_rfl
  refine ⟨g, hg, ?_⟩
  rw [regret, h1, hJ, h2]
  linarith

theorem ell_known_lower {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) :
    ∃ A : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ x : Learner (StrongDual ℝ (Ell p)) (Ell p), x.InBall →
      ∃ g : ℕ → StrongDual ℝ (Ell p), (∀ t, ‖g t‖ = 1) ∧
        √(1 / (p.toReal - 1) * T) - A * ((1 + log T) / √T) ≤ regret x g T := by
  obtain ⟨h1', h2'⟩ := toReal_mem h1 h2
  obtain ⟨q, hq, hqt, hpq, hq1⟩ := exists_conj h1'
  have h3 : 1 ≤ 1 / (p.toReal - 1) := (one_le_div (by linarith)).2 (by linarith)
  have hq2 : 2 ≤ q.toReal := by linarith
  refine ⟨2 * lowConst q.toReal + (q.toReal - 1), fun T hT x _ => ?_⟩
  obtain ⟨J, hJ⟩ := exists_cube_map hqt (ell_dual_isometry (p := p) hpq) T
  obtain ⟨g, hg, h4⟩ := exists_known_losses (by linarith) J hJ x
  refine ⟨g, hg, le_trans ?_ h4⟩
  rw [← hq1]
  exact radSeq_ge hq2 hT

/-! ## The price with a known horizon -/

theorem knownPrice_ell {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) :
    knownPrice (Ell p) = ((1 / √(p.toReal - 1) : ℝ) : EReal) := by
  obtain ⟨h1', h2'⟩ := toReal_mem h1 h2
  have hp : 0 < p.toReal - 1 := by linarith
  have hsq : ∀ T : ℕ, √(1 / (p.toReal - 1) * T) = 1 / √(p.toReal - 1) * √T := fun T => by
    rw [sqrt_mul (by positivity), sqrt_div zero_le_one, sqrt_one]
  have hT : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine le_antisymm (iInf₂_le _ ?_) (le_iInf₂ fun C hC => EReal.coe_le_coe_iff.2 ?_)
  · refine ⟨fun _ => 1, Asymptotics.isLittleO_const_left.2 (Or.inr ?_), fun T => ?_⟩
    · refine (tendsto_sqrt_atTop.comp hT).congr fun T => ?_
      simp [abs_of_nonneg (sqrt_nonneg _)]
    · obtain ⟨x, hx, h⟩ := ell_known_upper h1 h2 T one_pos
      exact ⟨x, hx, fun g hg => by rw [← hsq]; exact h g hg⟩
  · obtain ⟨r, hr, hC⟩ := hC
    obtain ⟨A, hA⟩ := ell_known_lower h1 h2
    -- `1/√(p-1) ≤ C + A (1 + log T)/T + r(T)/√T`
    have hlim : Tendsto (fun T : ℕ => C + A * (1 / (T : ℝ) + log T / T) + r T / √T) atTop (𝓝 C) := by
      have l1 : Tendsto (fun T : ℕ => 1 / (T : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      have l2 : Tendsto (fun T : ℕ => log T / T) atTop (𝓝 0) := by
        have := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hT
        simpa [Function.comp_def] using this
      have l3 : Tendsto (fun T : ℕ => r T / √T) atTop (𝓝 0) := hr.tendsto_div_nhds_zero
      have := ((l1.add l2).const_mul A).const_add C |>.add l3
      simpa using this
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with T hT1
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
    have hs : 0 < √(T : ℝ) := sqrt_pos.2 hT0
    have hs2 : √(T : ℝ) * √T = T := mul_self_sqrt hT0.le
    obtain ⟨x, hx, h3⟩ := hC T
    obtain ⟨g, hg, h4⟩ := hA T hT1 x hx
    have h5 := h4.trans (h3 g fun t => (hg t).le)
    rw [hsq] at h5
    refine le_of_mul_le_mul_right ?_ hs
    have e1 : (C + A * (1 / (T : ℝ) + log T / T) + r T / √T) * √T
        = C * √T + A * ((1 + log T) / √T) + r T := by
      have e2 : (1 / (T : ℝ) + log T / T) * √T = (1 + log T) / √T := by
        rw [← add_div, div_mul_eq_mul_div, div_eq_div_iff hT0.ne' hs.ne', mul_assoc, hs2]
      rw [add_mul, add_mul, mul_assoc A, e2, div_mul_cancel₀ _ hs.ne']
    rw [e1]
    linarith

end HorizonPrices
