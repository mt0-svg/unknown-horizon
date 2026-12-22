/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Martingale
public import HorizonPrices.Lp.Radial
public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section

/-!
# The game on the norm inside `ℓ_q^n`

A function on the cube `{0, 1}^n` with the norm of `L_q` for the uniform measure is
a vector of `ℓ_q^(2^n)`. If `S` does not depend on the coordinate `i` and `σ` is the sign of this coordinate, the norm of
`S ± a σ S / ‖S‖` is the mean of order `q` of `‖S‖ ± a`. So a tree of moves of the norm with `n` moves of this kind is a
fair tree in `ℓ_q^(2^n)` (`mean_le_value`).
-/

open Real Finset UnknownHorizon
open scoped ENNReal

namespace HorizonPrices

variable {n : ℕ} {q : ℝ}

/-- The functions on the cube. -/
abbrev Cube (n : ℕ) : Type := (Fin n → Bool) → ℝ

/-- The norm of `L_q` for the uniform measure on the cube. -/
noncomputable def cubeNorm (q : ℝ) (f : Cube n) : ℝ := ((∑ x, |f x| ^ q) / 2 ^ n) ^ (1 / q)

theorem cubeNorm_nonneg (q : ℝ) (f : Cube n) : 0 ≤ cubeNorm q f := by unfold cubeNorm; positivity

theorem card_cube : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp

theorem cubeNorm_const (hq : 0 < q) (a : ℝ) : cubeNorm q (fun _ : Fin n → Bool => a) = |a| := by
  rw [cubeNorm, sum_const, card_univ, nsmul_eq_mul, card_cube, mul_div_cancel_left₀ _ (by positivity),
    ← rpow_mul (abs_nonneg a), mul_one_div_cancel hq.ne', rpow_one]

/-- `f` depends on the coordinates before `i` only. -/
def Before (i : ℕ) (f : Cube n) : Prop := ∀ x y : Fin n → Bool, (∀ j : Fin n, (j : ℕ) < i → x j = y j) → f x = f y

theorem Before.mono {i i' : ℕ} (h : i ≤ i') {f : Cube n} (hf : Before i f) : Before i' f :=
  fun x y hxy => hf x y fun j hj => hxy j (hj.trans_le h)

theorem before_const (i : ℕ) (a : ℝ) : Before i (fun _ : Fin n → Bool => a) := fun _ _ _ => rfl

/-- The sign of a coordinate. -/
def bsign (b : Bool) : ℝ := if b then 1 else -1

theorem bsign_not (b : Bool) : bsign (!b) = -bsign b := by cases b <;> simp [bsign]

theorem abs_bsign (b : Bool) : |bsign b| = 1 := by cases b <;> simp [bsign]

/-- Changing one coordinate. -/
def flipAt (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x => Function.update x i (!x i)) fun x => by
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]

theorem flipAt_apply (i : Fin n) (x : Fin n → Bool) : flipAt i x = Function.update x i (!x i) := rfl

/-- The mean over one coordinate. -/
theorem sum_bsign {i : Fin n} {f : Cube n} (hf : Before (i : ℕ) f) (u q : ℝ) :
    ∑ x, |(1 + u * bsign (x i)) * f x| ^ q = (|1 + u| ^ q + |1 - u| ^ q) / 2 * ∑ x, |f x| ^ q := by
  have h1 : ∑ x, |(1 + u * bsign (x i)) * f x| ^ q = ∑ x, |(1 - u * bsign (x i)) * f x| ^ q := by
    rw [← Equiv.sum_comp (flipAt i)]
    refine sum_congr rfl fun x _ => ?_
    have e1 : f (flipAt i x) = f x := hf _ _ fun j hj => by
      have : j ≠ i := fun h => by rw [h] at hj; exact lt_irrefl _ hj
      rw [flipAt_apply, Function.update_of_ne this]
    have e2 : (flipAt i x) i = !x i := by rw [flipAt_apply, Function.update_self]
    rw [e1, e2, bsign_not, mul_neg, ← sub_eq_add_neg]
  have h2 : ∑ x, |(1 + u * bsign (x i)) * f x| ^ q + ∑ x, |(1 - u * bsign (x i)) * f x| ^ q
      = (|1 + u| ^ q + |1 - u| ^ q) * ∑ x, |f x| ^ q := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [abs_mul, abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _), mul_rpow (abs_nonneg _) (abs_nonneg _), ← add_mul]
    congr 1
    cases x i
    · simp only [bsign, Bool.false_eq_true, ite_false, mul_neg, mul_one, sub_neg_eq_add, ← sub_eq_add_neg]
      ring
    · simp only [bsign, ite_true, mul_one]
  linarith

theorem cubeNorm_smul (hq : 0 < q) (a : ℝ) (f : Cube n) : cubeNorm q (a • f) = |a| * cubeNorm q f := by
  have h1 : ∑ x, |(a • f) x| ^ q = |a| ^ q * ∑ x, |f x| ^ q := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [cubeNorm, h1, mul_div_assoc, mul_rpow (by positivity) (by positivity), ← rpow_mul (abs_nonneg a),
    mul_one_div_cancel hq.ne', rpow_one, cubeNorm]

theorem cubeNorm_bsign_mul {i : Fin n} {f : Cube n} (hf : Before (i : ℕ) f) (u : ℝ) :
    cubeNorm q (fun x => (1 + u * bsign (x i)) * f x) = cubeNorm q f * mean2 q 1 u := by
  rw [cubeNorm, sum_bsign hf, mul_div_assoc, mul_comm, mul_rpow (by positivity) (by positivity), cubeNorm, mean2]

/-- The step for the first move: along `f`, or along a constant if `f = 0`. -/
theorem exists_line_step (hq : 0 < q) {i : ℕ} {f : Cube n} (hf : Before i f) (a : ℝ) :
    ∃ g : Cube n, cubeNorm q g = |a| ∧ Before i (f + g) ∧ Before i (f - g) ∧
      cubeNorm q (f + g) = |cubeNorm q f + a| ∧ cubeNorm q (f - g) = |cubeNorm q f - a| := by
  rcases (cubeNorm_nonneg q f).eq_or_lt with h0 | h0
  · -- a function with norm `0` is `0`
    have hf0 : f = 0 := by
      have h1 : (∑ x, |f x| ^ q) / 2 ^ n = 0 := by
        by_contra h
        have h2 : 0 < (∑ x, |f x| ^ q) / 2 ^ n := lt_of_le_of_ne (by positivity) (Ne.symm h)
        exact (rpow_pos_of_pos h2 (1 / q)).ne h0
      have h2 : ∑ x, |f x| ^ q = 0 := (div_eq_zero_iff.1 h1).resolve_right (by positivity)
      funext x
      have h3 := (sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 h2 x (mem_univ x)
      exact abs_eq_zero.1 ((rpow_eq_zero (abs_nonneg _) hq.ne').1 h3)
    subst hf0
    refine ⟨fun _ => a, cubeNorm_const hq a, ?_, ?_, ?_, ?_⟩
    · rw [zero_add]; exact before_const i a
    · rw [zero_sub]; exact before_const i (-a)
    · rw [← h0, zero_add, zero_add, cubeNorm_const hq]
    · rw [← h0, zero_sub, zero_sub]
      exact cubeNorm_const hq (-a)
  · set r := cubeNorm q f with hr
    have e1 : f + (a / r) • f = ((r + a) / r) • f := by
      rw [add_div, div_self h0.ne', add_smul, one_smul]
    have e2 : f - (a / r) • f = ((r - a) / r) • f := by
      rw [sub_div, div_self h0.ne', sub_smul, one_smul]
    have hsm : ∀ c : ℝ, cubeNorm q ((c / r) • f) = |c| := fun c => by
      rw [cubeNorm_smul hq, ← hr, abs_div, abs_of_pos h0, div_mul_cancel₀ _ h0.ne']
    have hb : ∀ c : ℝ, Before i (c • f) := fun c x y hxy => by
      rw [Pi.smul_apply, Pi.smul_apply, hf x y hxy]
    refine ⟨(a / r) • f, hsm a, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact hb _
    · rw [e2]; exact hb _
    · rw [e1]; exact hsm _
    · rw [e2]; exact hsm _

/-- The step for the second move: `a σ f / ‖f‖`, with a new sign `σ`. -/
theorem exists_rad_step (hq : 0 < q) {i : ℕ} (hi : i < n) {f : Cube n} (hf : Before i f) (a : ℝ) :
    ∃ g : Cube n, cubeNorm q g = |a| ∧ Before (i + 1) (f + g) ∧ Before (i + 1) (f - g) ∧
      cubeNorm q (f + g) = mean2 q (cubeNorm q f) a ∧ cubeNorm q (f - g) = mean2 q (cubeNorm q f) a := by
  rcases (cubeNorm_nonneg q f).eq_or_lt with h0 | h0
  · obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_line_step hq hf a
    refine ⟨g, h1, h2.mono (Nat.le_succ i), h3.mono (Nat.le_succ i), ?_, ?_⟩
    · rw [h4, ← h0, mean2_zero hq, zero_add]
    · rw [h5, ← h0, mean2_zero hq, zero_sub, abs_neg]
  · set r := cubeNorm q f with hr
    set j : Fin n := ⟨i, hi⟩ with hj
    have hf' : Before (j : ℕ) f := hf
    have hn : ∀ u : ℝ, cubeNorm q (fun x => (1 + u * bsign (x j)) * f x) = mean2 q r (r * u) := fun u => by
      have h1 := mean2_smul hq h0.le 1 u
      rw [mul_one] at h1
      rw [cubeNorm_bsign_mul hf', ← hr, h1]
    have hb : ∀ u : ℝ, Before (i + 1) (fun x : Fin n → Bool => (1 + u * bsign (x j)) * f x) := fun u x y hxy => by
      simp only
      rw [hf x y fun j' hj' => hxy j' (hj'.trans (Nat.lt_succ_self i)), hxy j (Nat.lt_succ_self i)]
    have hra : r * (a / r) = a := mul_div_cancel₀ _ h0.ne'
    have e1 : f + (fun x => a / r * bsign (x j) * f x) = fun x => (1 + a / r * bsign (x j)) * f x := by
      funext x
      rw [Pi.add_apply]
      ring
    have e2 : f - (fun x => a / r * bsign (x j) * f x) = fun x => (1 + -(a / r) * bsign (x j)) * f x := by
      funext x
      rw [Pi.sub_apply]
      ring
    refine ⟨fun x => a / r * bsign (x j) * f x, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : cubeNorm q (fun x => a / r * bsign (x j) * f x) = cubeNorm q ((a / r) • f) := by
        have h2 : ∀ x : Fin n → Bool, |a / r * bsign (x j) * f x| = |((a / r) • f) x| := fun x => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_mul, abs_bsign, mul_one]
        rw [cubeNorm, cubeNorm, sum_congr rfl fun x _ => congrArg (· ^ q) (h2 x)]
      rw [h1, cubeNorm_smul hq, ← hr, abs_div, abs_of_pos h0, div_mul_cancel₀ _ h0.ne']
    · rw [e1]; exact hb _
    · rw [e2]; exact hb _
    · rw [e1, hn, hra]
    · rw [e2, hn, mul_neg, hra, mean2, mean2, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (|r - a| ^ q)]

/-! ## The trees of moves are fair trees -/

namespace RTree

/-- The number of moves of the second kind on the longest path. -/
def rads : RTree → ℕ
  | .leaf => 0
  | .line _ p p' => max p.rads p'.rads
  | .rad _ p => p.rads + 1

end RTree

section Real

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : ℝ}

theorem gain_norm : Gain (fun S : Y => ‖S‖) (fun S => ‖S‖) where
  add_le := norm_add_le
  smul r S hr := by rw [norm_smul, norm_of_nonneg hr]
  nonneg := norm_nonneg
  pair S := by rw [norm_neg, two_mul]

theorem mean_le_value (hC : 0 ≤ C) (hT : TreeBound (fun S : Y => ‖S‖) (fun S => ‖S‖) C) (hq : 0 < q)
    (J : Cube n →ₗ[ℝ] Y) (hJ : ∀ f, ‖J f‖ = cubeNorm q f) (t : RTree) {i : ℕ} (hi : i + t.rads ≤ n) {f : Cube n}
    (hf : Before i f) {W : ℝ} (hW : 0 ≤ W) :
    t.mean C q ‖J f‖ W ≤ homValue (fun S : Y => ‖S‖) (fun S => ‖S‖) C (J f) W := by
  have hG := gain_norm (Y := Y)
  induction t generalizing i f W with
  | leaf => exact le_homValue hG hC hT (J f) hW
  | line a p p' ih ih' =>
    obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_line_step hq hf a
    have hW' : 0 ≤ W + a ^ 2 := by positivity
    have h6 := ih ((Nat.add_le_add_left (le_max_left _ _) i).trans hi) h2 hW'
    have h7 := ih' ((Nat.add_le_add_left (le_max_right _ _) i).trans hi) h3 hW'
    have h8 := treeValue_step (P := fun _ => True) hG (homBound hC hT) (y := J g) trivial (J f) hW
    rw [hJ g, h1, sq_abs, ← map_add, ← map_sub] at h8
    rw [hJ, h4, ← hJ f] at h6
    rw [hJ, h5, ← hJ f] at h7
    have h9 : (homValue (fun S : Y => ‖S‖) (fun S => ‖S‖) C (J (f + g)) (W + a ^ 2)
      + homValue (fun S : Y => ‖S‖) (fun S => ‖S‖) C (J (f - g)) (W + a ^ 2)) / 2
        ≤ homValue (fun S : Y => ‖S‖) (fun S => ‖S‖) C (J f) W := h8
    simp only [RTree.mean]
    linarith
  | rad a p ih =>
    have hi' : i + (p.rads + 1) ≤ n := hi
    obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_rad_step hq (by omega : i < n) hf a
    have hW' : 0 ≤ W + a ^ 2 := by positivity
    have h6 := ih (by omega : i + 1 + p.rads ≤ n) h2 hW'
    have h7 := ih (by omega : i + 1 + p.rads ≤ n) h3 hW'
    have h8 := treeValue_step (P := fun _ => True) hG (homBound hC hT) (y := J g) trivial (J f) hW
    rw [hJ g, h1, sq_abs, ← map_add, ← map_sub] at h8
    rw [hJ, h4, ← hJ f] at h6
    rw [hJ, h5, ← hJ f] at h7
    have h9 : (homValue (fun S : Y => ‖S‖) (fun S => ‖S‖) C (J (f + g)) (W + a ^ 2)
      + homValue (fun S : Y => ‖S‖) (fun S => ‖S‖) C (J (f - g)) (W + a ^ 2)) / 2
        ≤ homValue (fun S : Y => ‖S‖) (fun S => ‖S‖) C (J f) W := h8
    simp only [RTree.mean]
    linarith

/-- If `C` bounds the trees of `Y` and `Y` contains the cubes, `C` bounds the trees of moves of the norm. -/
theorem rtree_mean_nonpos (hC : 0 ≤ C) (hT : TreeBound (fun S : Y => ‖S‖) (fun S => ‖S‖) C) (hq : 0 < q)
    (hJ : ∀ n : ℕ, ∃ J : Cube n →ₗ[ℝ] Y, ∀ f, ‖J f‖ = cubeNorm q f) (t : RTree) {W : ℝ} (hW : 0 ≤ W) :
    t.mean C q 0 W ≤ 0 := by
  obtain ⟨J, hJ⟩ := hJ t.rads
  have h1 := mean_le_value hC hT hq J hJ t (i := 0) (by omega) (before_const 0 0) hW
  have h2 : J (fun _ => 0) = 0 := map_zero J
  rw [h2, norm_zero] at h1
  exact h1.trans (treeValue_zero_le (homBound hC hT) hW)

end Real

/-! ## The cubes in `ℓ_q^n` -/

/-- The space `ℓ_q^(2^n)` with its norm divided by `2^(n/q)`. -/
theorem exists_cube_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (hY : ∀ n : ℕ, Nonempty (PiLp q (fun _ : Fin n => ℝ) →ₗᵢ[ℝ] Y)) (n : ℕ) :
    ∃ J : Cube n →ₗ[ℝ] Y, ∀ f, ‖J f‖ = cubeNorm q.toReal f := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  obtain ⟨I⟩ := hY (2 ^ n)
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  set c : ℝ := (1 / 2 ^ n) ^ (1 / q.toReal) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨I.toLinearMap ∘ₗ (WithLp.linearEquiv q ℝ (Fin (2 ^ n) → ℝ)).symm.toLinearMap ∘ₗ
    (c • LinearMap.funLeft ℝ ℝ e.symm), fun f => ?_⟩
  have h1 : ‖(WithLp.linearEquiv q ℝ (Fin (2 ^ n) → ℝ)).symm (c • LinearMap.funLeft ℝ ℝ e.symm f)‖
      = cubeNorm q.toReal f := by
    rw [PiLp.norm_eq_sum hq0]
    have h2 : ∑ i, ‖((WithLp.linearEquiv q ℝ (Fin (2 ^ n) → ℝ)).symm (c • LinearMap.funLeft ℝ ℝ e.symm f)) i‖ ^ q.toReal
        = c ^ q.toReal * ∑ x, |f x| ^ q.toReal := by
      rw [mul_sum, ← Equiv.sum_comp e]
      refine sum_congr rfl fun x _ => ?_
      have h3 : ((WithLp.linearEquiv q ℝ (Fin (2 ^ n) → ℝ)).symm (c • LinearMap.funLeft ℝ ℝ e.symm f)) (e x)
          = c * f x := by
        simp [LinearMap.funLeft_apply]
      rw [h3, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0, mul_rpow hc0 (abs_nonneg _)]
    rw [h2, hc, ← rpow_mul (by positivity), one_div_mul_cancel hq0.ne', rpow_one, cubeNorm, one_div_mul_eq_div]
  rw [← h1]
  exact I.norm_map _

/-- **`ω(q - 1)` is a lower bound of the price** when the dual contains `ℓ_q^n` for every `n`. -/
theorem omega_le_price {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (h2 : 2 < q) (hq : q ≠ ⊤)
    (hX : ∀ n : ℕ, Nonempty (PiLp q (fun _ : Fin n => ℝ) →ₗᵢ[ℝ] StrongDual ℝ X)) :
    (omega (q.toReal - 1) : EReal) ≤ price X := by
  have h2' : 2 < q.toReal := by
    have h := (ENNReal.toReal_lt_toReal (by norm_num) hq).2 h2
    simpa using h
  rw [price_eq_martingaleConst]
  refine le_iInf₂ fun C hC => EReal.coe_le_coe_iff.2 ?_
  exact omega_le_of_radial h2' fun t W hW =>
    rtree_mean_nonpos hC.1 hC.2 (by linarith) (exists_cube_map hq hX) t hW

end HorizonPrices
