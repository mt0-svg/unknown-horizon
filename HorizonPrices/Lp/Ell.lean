/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Lp.Cube
public import HorizonPrices.Lp.Smooth
public import UnknownHorizon.Main
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# The price of `ℓ_p` for `1 < p ≤ 2`

`ℓ_p` satisfies the hypothesis of `price_le_omega` (`ell_C`), and its dual contains `ℓ_q^n` for every `n`, where
`q` is the conjugate exponent (`ell_dual_isometry`).
-/

open Real Set Filter Topology UnknownHorizon
open scoped ENNReal

namespace HorizonPrices

/-! ## Two numbers -/

/-- `((1 + u)^p + (1 - u)^p) / 2` against its expansion of order two. -/
theorem two_point_one {p u : ℝ} (h1 : 1 < p) (h2 : p ≤ 2) (hu : u ∈ Icc (0 : ℝ) 1) :
    1 + p / 2 * ((p - 1) * u ^ 2) ≤ ((1 + u) ^ p + (1 - u) ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have dplus : ∀ (r : ℝ) {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun u : ℝ => (1 + u) ^ r) (r * (1 + u) ^ (r - 1)) u := fun r u hu => by
    refine (((hasDerivAt_id u).const_add 1).rpow_const (Or.inl ?_)).congr_deriv (by simp)
    simp only [id]
    linarith [hu.1]
  have dminus : ∀ (r : ℝ) {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun u : ℝ => (1 - u) ^ r) (-(r * (1 - u) ^ (r - 1))) u := fun r u hu => by
    refine (((hasDerivAt_id u).const_sub 1).rpow_const (Or.inl ?_)).congr_deriv (by simp)
    simp only [id]
    linarith [hu.2]
  have cplus : ∀ {r : ℝ}, 0 ≤ r → ContinuousOn (fun u : ℝ => (1 + u) ^ r) (Icc 0 1) := fun {r} hr =>
    ((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hr).continuousOn
  have cminus : ∀ {r : ℝ}, 0 ≤ r → ContinuousOn (fun u : ℝ => (1 - u) ^ r) (Icc 0 1) := fun {r} hr =>
    ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hr).continuousOn
  have hint : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  -- the first derivative is nonnegative
  have hH : MonotoneOn (fun u : ℝ => (1 + u) ^ (p - 1) - (1 - u) ^ (p - 1) - 2 * (p - 1) * u) (Icc 0 1) := by
    have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u : ℝ => (1 + u) ^ (p - 1) - (1 - u) ^ (p - 1) - 2 * (p - 1) * u)
        ((p - 1) * (1 + u) ^ (p - 1 - 1) - -((p - 1) * (1 - u) ^ (p - 1 - 1)) - 2 * (p - 1) * 1) u := fun u hu =>
      ((dplus (p - 1) hu).fun_sub (dminus (p - 1) hu)).fun_sub ((hasDerivAt_id u).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (((cplus hp1.le).sub (cminus hp1.le)).sub (continuous_const.mul continuous_id).continuousOn) ?_ fun u hu => ?_
    · rw [hint]
      exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
    · rw [hint] at hu
      rw [(hd u hu).deriv]
      have a0 : 0 < 1 + u := by linarith [hu.1]
      have b0 : 0 < 1 - u := by linarith [hu.2]
      set a := (1 + u) ^ (p - 1 - 1)
      set b := (1 - u) ^ (p - 1 - 1)
      have ha : 0 < a := rpow_pos_of_pos a0 _
      have hb : 0 < b := rpow_pos_of_pos b0 _
      have hab : 1 ≤ a * b := by
        rw [← mul_rpow a0.le b0.le]
        refine one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos a0 b0) ?_ (by linarith)
        linarith [sq_nonneg u, (by ring : (1 + u) * (1 - u) = 1 - u ^ 2)]
      have hs : 2 ≤ a + b := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        linarith [sq_nonneg (a - b), (by ring : (a + b) ^ 2 = (a - b) ^ 2 + 4 * (a * b))]
      have := mul_le_mul_of_nonneg_left hs hp1.le
      linarith
  have hF : MonotoneOn (fun u : ℝ => ((1 + u) ^ p + (1 - u) ^ p) / 2 - p / 2 * ((p - 1) * u ^ 2)) (Icc 0 1) := by
    have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt
        (fun u : ℝ => ((1 + u) ^ p + (1 - u) ^ p) / 2 - p / 2 * ((p - 1) * u ^ 2))
        ((p * (1 + u) ^ (p - 1) + -(p * (1 - u) ^ (p - 1))) / 2 - p / 2 * ((p - 1) * (2 * u))) u := fun u hu =>
      (((dplus p hu).fun_add (dminus p hu)).div_const 2).fun_sub
        ((((hasDerivAt_pow 2 u).congr_deriv (by simp)).const_mul (p - 1)).const_mul (p / 2))
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((((cplus hp0.le).add (cminus hp0.le)).div_const 2).sub
        (continuous_const.mul (continuous_const.mul (continuous_pow 2))).continuousOn) ?_ fun u hu => ?_
    · rw [hint]
      exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
    · rw [hint] at hu
      rw [(hd u hu).deriv]
      have h3 := hH ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hu) hu.1.le
      simp only [add_zero, sub_zero, one_rpow, mul_zero, sub_self] at h3
      have h4 := mul_nonneg (by linarith : 0 ≤ p / 2) h3
      linarith
  have h3 := hF ⟨le_rfl, zero_le_one⟩ hu hu.1
  simp only [add_zero, sub_zero, one_rpow] at h3
  linarith

/-- The inequality for two numbers, when the first one is the larger. -/
theorem two_point_aux {p s t : ℝ} (h1 : 1 < p) (h2 : p ≤ 2) (hs : 0 < s) (ht : 0 ≤ t) (hts : t ≤ s) :
    (s ^ 2 + (p - 1) * t ^ 2) ^ (p / 2) ≤ ((s + t) ^ p + (s - t) ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set u := t / s with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hs).2 hts
  have hsu : s * u = t := mul_div_cancel₀ _ hs.ne'
  have e1 : s ^ 2 + (p - 1) * t ^ 2 = s ^ 2 * (1 + (p - 1) * u ^ 2) := by rw [← hsu]; ring
  have e2 : (s ^ 2) ^ (p / 2) = s ^ p := by
    rw [← rpow_two, ← rpow_mul hs.le]
    congr 1
    ring
  have e3 : s + t = s * (1 + u) := by rw [← hsu]; ring
  have e4 : s - t = s * (1 - u) := by rw [← hsu]; ring
  have h3 : (1 + (p - 1) * u ^ 2) ^ (p / 2) ≤ 1 + p / 2 * ((p - 1) * u ^ 2) :=
    rpow_one_add_le_one_add_mul_self (by linarith [mul_nonneg hp1.le (sq_nonneg u)]) (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (two_point_one h1 h2 ⟨hu0, hu1⟩)) (rpow_nonneg hs.le p)
  rw [e1, mul_rpow (sq_nonneg s) (by positivity), e2, e3, e4, mul_rpow hs.le (by linarith), mul_rpow hs.le (by linarith)]
  linarith

theorem abs_add_sub_rpow (s t p : ℝ) : |s + t| ^ p + |s - t| ^ p = (|s| + |t|) ^ p + |(|s| - |t|)| ^ p := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (add_nonneg hs ht)]
  · rw [abs_of_nonneg hs, abs_of_nonpos ht, sub_neg_eq_add, ← sub_eq_add_neg,
      abs_of_nonneg (by linarith : 0 ≤ s - t), add_comm]
  · rw [abs_of_nonpos hs, abs_of_nonneg ht, abs_of_nonpos (by linarith : s - t ≤ 0), neg_sub_left, abs_neg,
      show -(s - t) = -s + t by ring, add_comm t s, add_comm]
  · rw [abs_of_nonpos hs, abs_of_nonpos ht, abs_of_nonpos (add_nonpos hs ht), neg_sub_neg, abs_sub_comm t s, neg_add]

/-- **The inequality for two numbers**, due to Gross (Amer. J. Math. 97 (1975)). -/
theorem two_point {p : ℝ} (h1 : 1 < p) (h2 : p ≤ 2) (s t : ℝ) :
    (s ^ 2 + (p - 1) * t ^ 2) ^ (p / 2) ≤ (|s + t| ^ p + |s - t| ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [abs_add_sub_rpow]
  rcases le_total |t| |s| with h | h
  · rcases (abs_nonneg s).eq_or_lt with h0 | h0
    · have hs : s = 0 := abs_eq_zero.1 h0.symm
      have ht : t = 0 := abs_eq_zero.1 (le_antisymm (by rwa [← h0] at h) (abs_nonneg t))
      subst hs ht
      simp [zero_rpow hp0.ne', zero_rpow (by linarith : p / 2 ≠ 0)]
    · have h3 := two_point_aux h1 h2 h0 (abs_nonneg t) h
      rwa [sq_abs, sq_abs, ← abs_of_nonneg (sub_nonneg.2 h)] at h3
  · rcases (abs_nonneg t).eq_or_lt with h0 | h0
    · have ht : t = 0 := abs_eq_zero.1 h0.symm
      have hs : s = 0 := abs_eq_zero.1 (le_antisymm (by rwa [← h0] at h) (abs_nonneg s))
      subst hs ht
      simp [zero_rpow hp0.ne', zero_rpow (by linarith : p / 2 ≠ 0)]
    · have h3 := two_point_aux h1 h2 h0 (abs_nonneg s) h
      rw [sq_abs, sq_abs, ← abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm |t|, add_comm |t|] at h3
      refine le_trans (rpow_le_rpow (by positivity) ?_ (by positivity)) h3
      have h4 : s ^ 2 ≤ t ^ 2 := sq_le_sq.2 h
      have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 2 - p)
      linarith

/-- Hölder's inequality for two terms, as it is used at each coordinate. -/
theorem holder_two {p a b A B : ℝ} (h1 : 1 < p) (h2 : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    a ^ p * A ^ (2 - p) + b ^ p * B ^ (2 - p) ≤ (a ^ 2 + b ^ 2) ^ (p / 2) * (A ^ 2 + B ^ 2) ^ ((2 - p) / 2) := by
  have hp0 : 0 < p := by linarith
  rcases h2.eq_or_lt with rfl | h2
  · simp
  have hr : 0 < 2 - p := by linarith
  have hpq : (2 / p).HolderConjugate (2 / (2 - p)) := by
    refine Real.holderConjugate_iff.2 ⟨by rw [lt_div_iff₀ hp0]; linarith, ?_⟩
    rw [inv_div, inv_div]
    ring
  have h := Real.inner_le_Lp_mul_Lq Finset.univ ![a ^ p, b ^ p] ![A ^ (2 - p), B ^ (2 - p)] hpq
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : ∀ {x r : ℝ}, 0 ≤ x → 0 < r → |x ^ r| ^ (2 / r) = x ^ 2 := fun {x r} hx hr => by
    rw [abs_of_nonneg (rpow_nonneg hx r), ← rpow_mul hx, mul_div_cancel₀ _ hr.ne', rpow_two]
  rwa [e ha hp0, e hb hp0, e hA hr, e hB hr, one_div_div, one_div_div] at h

/-! ## `ℓ_p` satisfies the hypothesis of `price_le_omega` -/

/-- **The inequality of Ball, Carlen and Lieb for `ℓ_p`**, `1 < p ≤ 2` (Invent. Math. 115 (1994), Theorem 1(a)). -/
theorem ell_C {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p.toReal) (h2 : p.toReal ≤ 2) (x y : Ell p) :
    ‖x‖ ^ 2 + (p.toReal - 1) * ‖y‖ ^ 2 ≤ ((‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal) / 2) ^ (2 / p.toReal) := by
  set P := p.toReal with hP
  have hP0 : 0 < P := by linarith
  have hP1 : 0 ≤ P - 1 := by linarith
  set c := √(P - 1) with hc
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc2 : c ^ 2 = P - 1 := sq_sqrt hP1
  set A := ‖x‖ with hA
  set B := c * ‖y‖ with hB
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := mul_nonneg hc0 (norm_nonneg _)
  set Z := A ^ 2 + B ^ 2 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set M := (‖x + y‖ ^ P + ‖x - y‖ ^ P) / 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hZe : ‖x‖ ^ 2 + (P - 1) * ‖y‖ ^ 2 = Z := by rw [hZ, hB, mul_pow, hc2]
  rw [hZe]
  -- the sums
  have s1 := (lp.hasSum_norm hP0 x).mul_right (A ^ (2 - P))
  have s2 := ((lp.hasSum_norm hP0 y).mul_left (c ^ P)).mul_right (B ^ (2 - P))
  have s3 := (((lp.hasSum_norm hP0 (x + y)).add (lp.hasSum_norm hP0 (x - y))).div_const 2).mul_left (Z ^ ((2 - P) / 2))
  have h3 := hasSum_le (fun i => ?_) (s1.add s2) s3
  swap
  · have h4 := holder_two h1 h2 (abs_nonneg (x i)) (mul_nonneg hc0 (abs_nonneg (y i))) hA0 hB0
    have h5 := two_point h1 h2 (x i) (y i)
    have e1 : |x i| ^ 2 + (c * |y i|) ^ 2 = x i ^ 2 + (P - 1) * y i ^ 2 := by rw [mul_pow, hc2, sq_abs, sq_abs]
    rw [e1, mul_rpow hc0 (abs_nonneg _), ← hZ] at h4
    have h6 := mul_le_mul_of_nonneg_right h5 (rpow_nonneg hZ0 ((2 - P) / 2))
    have e2 : ‖(x + y) i‖ = |x i + y i| := by rw [lp.coeFn_add, Pi.add_apply, Real.norm_eq_abs]
    have e3 : ‖(x - y) i‖ = |x i - y i| := by rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    rw [← hP, e2, e3, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hsq : ∀ {a : ℝ}, 0 ≤ a → a ^ P * a ^ (2 - P) = a ^ 2 := fun {a} ha => by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_rpow hP0.ne', zero_mul, zero_pow two_ne_zero]
    · rw [← rpow_add ha, add_sub_cancel, rpow_two]
  rw [← hP, ← hA, hsq hA0, ← mul_rpow hc0 (norm_nonneg _), ← hB, hsq hB0, ← hZ, ← hM] at h3
  -- `Z ≤ Z^((2 - P)/2) M`
  rcases hZ0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h4 : Z ^ (P / 2) ≤ M := by
      have h5 : Z ^ ((2 - P) / 2) * Z ^ (P / 2) = Z := by
        rw [← rpow_add h0, show (2 - P) / 2 + P / 2 = 1 by ring, rpow_one]
      refine le_of_mul_le_mul_left ?_ (rpow_pos_of_pos h0 ((2 - P) / 2))
      rwa [h5]
    have h5 := rpow_le_rpow (rpow_nonneg hZ0 _) h4 (by positivity : 0 ≤ 2 / P)
    rwa [← rpow_mul hZ0, show P / 2 * (2 / P) = 1 by field_simp, rpow_one] at h5

/-! ## The dual contains `ℓ_q^n` -/

/-- The form `x ↦ ∑_{i < n} c_i x_i`. -/
noncomputable def ellForm (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] StrongDual ℝ (Ell p) :=
  Fintype.linearCombination ℝ fun i : Fin n => lp.evalCLM ℝ (fun _ : ℕ => ℝ) p (i : ℕ)

theorem ellForm_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (c : Fin n → ℝ) (x : Ell p) :
    ellForm p n c x = ∑ i, c i * x i := by
  rw [ellForm, Fintype.linearCombination_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- The vector with the coordinates `w` before `n`, and `0` after. -/
theorem exists_vec {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) {n : ℕ} (w : Fin n → ℝ) :
    ∃ x : Ell p, (∀ i : Fin n, x i = w i) ∧ ‖x‖ ^ p.toReal = ∑ i, |w i| ^ p.toReal := by
  set f : ℕ → ℝ := fun i => if h : i < n then w ⟨i, h⟩ else 0 with hf
  have hfi : ∀ i : Fin n, f i = w i := fun i => by simp [hf]
  refine ⟨∑ i ∈ Finset.range n, lp.single p i (f i), fun i => ?_, ?_⟩
  · rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range, i.2, ite_true]
    exact hfi i
  · rw [lp.norm_sum_single hp f (Finset.range n), ← Fin.sum_univ_eq_sum_range (fun i => ‖f i‖ ^ p.toReal)]
    exact Finset.sum_congr rfl fun i _ => by rw [hfi, Real.norm_eq_abs]

/-- **The dual of `ℓ_p` contains `ℓ_q^n`**, `q` conjugate to `p`. -/
theorem ell_dual_isometry {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.toReal.HolderConjugate q.toReal) (n : ℕ) :
    Nonempty (PiLp q (fun _ : Fin n => ℝ) →ₗᵢ[ℝ] StrongDual ℝ (Ell p)) := by
  have hp0 : 0 < p.toReal := hpq.pos
  have hq0 : 0 < q.toReal := hpq.symm.pos
  set P := p.toReal with hP
  set Q := q.toReal with hQ
  refine ⟨⟨(ellForm p n).comp (WithLp.linearEquiv q ℝ (Fin n → ℝ)).toLinearMap, fun c => ?_⟩⟩
  have hval : ∀ x : Ell p, ((ellForm p n).comp (WithLp.linearEquiv q ℝ (Fin n → ℝ)).toLinearMap) c x
      = ∑ i, c i * x i := fun x => ellForm_apply _ x
  have hnorm : ‖c‖ = (∑ i, |c i| ^ Q) ^ (1 / Q) := by
    rw [PiLp.norm_eq_sum hq0]
    simp only [Real.norm_eq_abs, ← hQ]
  set σ := ∑ i, |c i| ^ Q with hσ
  have hσ0 : 0 ≤ σ := by positivity
  rw [hnorm]
  refine ContinuousLinearMap.opNorm_eq_of_bounds (by positivity) (fun x => ?_) fun N hN h => ?_
  · -- Hölder
    rw [hval, Real.norm_eq_abs]
    have h1 := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |c i|) (fun i : Fin n => |x i|) hpq.symm
    simp only [abs_abs] at h1
    have h2 : (∑ i : Fin n, |x i| ^ P) ^ (1 / P) ≤ ‖x‖ := by
      have h3 := lp.sum_rpow_le_norm_rpow hp0 x (Finset.range n)
      rw [← Fin.sum_univ_eq_sum_range (fun i => ‖x i‖ ^ p.toReal)] at h3
      have h4 := rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / P)
      rwa [← rpow_mul (norm_nonneg x), mul_one_div_cancel hp0.ne', rpow_one] at h4
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · -- the vector that attains the norm
    rcases hσ0.eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow (by positivity)]
      exact hN
    obtain ⟨x, hx, hxn⟩ := exists_vec (p := p) hp0 fun i => SignType.sign (c i) * |c i| ^ (Q - 1)
    have hQ1 : 0 < Q - 1 := by linarith [hpq.symm.lt]
    have hPQ : (Q - 1) * P = Q := by
      have := hpq.mul_eq_add
      linarith
    have h1 : ∑ i, c i * x i = σ := Finset.sum_congr rfl fun i _ => by
      rw [hx, ← mul_assoc, mul_comm (c i), sign_mul_self]
      rcases (abs_nonneg (c i)).eq_or_lt with h2 | h2
      · rw [← h2, zero_mul, zero_rpow hq0.ne']
      · rw [mul_comm, ← rpow_add_one h2.ne', sub_add_cancel]
    have h2 : ‖x‖ ^ P = σ := by
      rw [hxn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_ne (c i) 0 with h3 | h3
      · rw [h3]
        simp [(zero_rpow hp0.ne' : (0 : ℝ) ^ p.toReal = 0), zero_rpow hq0.ne']
      · have h4 : |((SignType.sign (c i) : SignType) : ℝ)| = 1 := by
          rcases lt_or_gt_of_ne h3 with h5 | h5
          · simp [sign_neg h5]
          · simp [sign_pos h5]
        rw [abs_mul, h4, one_mul, abs_of_nonneg (by positivity), ← rpow_mul (abs_nonneg _), hPQ]
    have h3 : ‖x‖ = σ ^ (1 / P) := by
      rw [← h2, ← rpow_mul (norm_nonneg x), mul_one_div_cancel hp0.ne', rpow_one]
    have h4 := h x
    rw [hval, h1, Real.norm_eq_abs, abs_of_pos h0, h3] at h4
    have h5 : σ ^ (1 / Q) * σ ^ (1 / P) = σ := by
      rw [← rpow_add h0]
      have h6 := hpq.inv_add_inv_eq_one
      rw [one_div, one_div, add_comm, h6, rpow_one]
    refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos h0 (1 / P))
    rwa [h5]

/-! ## The price -/

theorem toReal_mem {p : ℝ≥0∞} (h1 : 1 < p) (h2 : p ≤ 2) : 1 < p.toReal ∧ p.toReal ≤ 2 := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) h2
  constructor
  · have h := (ENNReal.toReal_lt_toReal (by norm_num) hp).2 h1
    simpa using h
  · have h := (ENNReal.toReal_le_toReal hp (by norm_num)).2 h2
    simpa using h

/-- The conjugate exponent, as an extended real. -/
theorem exists_conj {p : ℝ≥0∞} (h1 : 1 < p.toReal) :
    ∃ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)), q ≠ ⊤ ∧ p.toReal.HolderConjugate q.toReal ∧ q.toReal - 1 = 1 / (p.toReal - 1) := by
  have hp : 0 < p.toReal - 1 := by linarith
  set Q := p.toReal / (p.toReal - 1) with hQ
  have hQ1 : Q - 1 = 1 / (p.toReal - 1) := by rw [hQ]; field_simp; ring
  have hQ2 : 1 ≤ Q := by
    have : 0 < 1 / (p.toReal - 1) := by positivity
    linarith
  have e : (ENNReal.ofReal Q).toReal = Q := ENNReal.toReal_ofReal (by linarith)
  refine ⟨ENNReal.ofReal Q, ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hQ2⟩, ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [e]
    refine Real.holderConjugate_iff.2 ⟨h1, ?_⟩
    rw [hQ, inv_div]
    field_simp
    ring
  · rw [e, hQ1]

theorem price_ell {p : ℝ≥0∞} [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p ≤ 2) :
    price (Ell p) = (omega (1 / (p.toReal - 1)) : EReal) := by
  obtain ⟨h1', h2'⟩ := toReal_mem h1 h2
  refine le_antisymm (price_le_omega h1' h2' (ell_C h1' h2')) ?_
  rcases h2'.eq_or_lt with h3 | h3
  · -- `ℓ_2`
    have : Nontrivial (Ell p) := by
      refine ⟨lp.single p 0 (1 : ℝ), 0, fun h => ?_⟩
      have h4 := congrArg (fun x : Ell p => x 0) h
      simp at h4
    have e : 1 / (p.toReal - 1) = 1 := by rw [h3]; norm_num
    rw [e, omega_one]
    exact (N1 (Ell p)).1
  · obtain ⟨q, hq, hqt, hpq, hq1⟩ := exists_conj h1'
    rw [← hq1]
    have hq2 : 2 < q := by
      have h4 : (2 : ℝ) < q.toReal := by
        have h5 : 1 < 1 / (p.toReal - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
        linarith
      refine (ENNReal.toReal_lt_toReal (by norm_num) hqt).1 ?_
      simpa using h4
    exact omega_le_price hq2 hqt (ell_dual_isometry hpq)

end HorizonPrices
