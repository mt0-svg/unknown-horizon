/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Lp.Top
public import UnknownHorizon.Prices
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

@[expose] public section

/-!
# The price in finite dimension, and its limit

* The price of a normed space of finite dimension is finite (`price_lt_top`), by a comparison with a Euclidean ball.
* If `X` sits in `Y` with a projection of norm `1` back to `X`, a learner of `Y` plays in `X` (`price_le_of_retract`).
  So the price of `ℓ_p^n` does not decrease with `n`, and is at most that of `ℓ_p`.
* If such projections of `X` tend to the identity, a bound of the prices of their ranges is a bound of the price of `X`
  (`price_le_of_approx`): the steps of a finite tree in the dual of `X` do not increase when they are restricted to the
  ranges, and the norms at its leaves tend to those of the tree. This gives the limit for `p < ∞`.
* For `p = ∞` the coordinate forms give `price ℓ_∞^n ≥ √n`.
-/

open Real Filter Topology UnknownHorizon
open scoped ENNReal

namespace HorizonPrices

section Finite

/-- The price of a normed space of finite dimension is finite. -/
theorem price_lt_top (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] : price X < ⊤ := by
  let A : StrongDual ℝ X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (StrongDual ℝ X))) := toEuclidean
  let L := A.toContinuousLinearMap
  let M := A.symm.toContinuousLinearMap
  have hML : ∀ S, M (L S) = S := A.symm_apply_apply
  have h := bodyPrice_le_ellipsoid (convex_closedBall (0 : X) 1) (isCompact_closedBall 0 1) L.toLinearMap
    (z := 0) (by simp) (a := (‖L‖ + 1)⁻¹) (b := ‖M‖ + 1) (by positivity) (by positivity) (fun S y hy => ?_)
    fun S => ?_
  · rw [bodyPrice_ball] at h
    exact h.trans_lt (EReal.coe_lt_top _)
  · have hy' : ‖y‖ ≤ 1 := by simpa using hy
    have h1 := S.le_opNorm y
    have h2 := M.le_opNorm (L S)
    rw [hML] at h2
    have h3 : ‖S‖ * ‖y‖ ≤ ‖S‖ := mul_le_of_le_one_right (norm_nonneg S) hy'
    rw [Real.norm_eq_abs] at h1
    change S 0 - S y ≤ (‖M‖ + 1) * ‖L S‖
    rw [map_zero]
    linarith [neg_abs_le (S y), norm_nonneg (L S)]
  · rw [(halfRange_ball S).1]
    change (‖L‖ + 1)⁻¹ * ‖L S‖ ≤ ‖S‖
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [L.le_opNorm S, norm_nonneg S]

theorem price_ellFin_lt_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : price (PiLp p fun _ : Fin n => ℝ) < ⊤ :=
  price_lt_top _

end Finite

section Retract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem norm_comp_le_of_contraction (f : StrongDual ℝ X) {P : Y →L[ℝ] X} (hP : ∀ y, ‖P y‖ ≤ ‖y‖) : ‖f.comp P‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun y =>
    (f.le_opNorm (P y)).trans (mul_le_mul_of_nonneg_left (hP y) (norm_nonneg f))

/-- If `X` sits in `Y` with a projection of norm `1` back, a learner of `Y` plays in `X`. -/
theorem price_le_of_retract (i : X →L[ℝ] Y) (P : Y →L[ℝ] X) (hi : ∀ x, ‖i x‖ ≤ ‖x‖) (hP : ∀ y, ‖P y‖ ≤ ‖y‖)
    (hPi : ∀ x, P (i x) = x) : price X ≤ price Y := by
  refine le_iInf₂ fun C hC => iInf₂_le C ?_
  obtain ⟨x, hx, r, hr, h1⟩ := hC
  refine ⟨fun t past => P (x t fun s => (past s).comp P), fun t past => (hP _).trans (hx _ _), r, hr, fun g hg T => ?_⟩
  refine le_trans (add_le_add_right ?_ _)
    (h1 (fun t => (g t).comp P) (fun t => (norm_comp_le_of_contraction (g t) hP).trans (hg t)) T)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have e : (∑ t ∈ Finset.range T, g t) z = (∑ t ∈ Finset.range T, (g t).comp P) (i z) := by
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, hPi]
  rw [e]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hi z) (norm_nonneg _))

end Retract

/-! ## Projections that tend to the identity -/

section Tree

variable {G G' : Type*} [NormedAddCommGroup G] [NormedAddCommGroup G']

/-- The image of a tree. -/
def pushTree (J : G →+ G') : FairTree G → FairTree G'
  | .leaf => .leaf
  | .node y t s => .node (J y) (pushTree J t) (pushTree J s)

theorem mean_pushTree (J : G →+ G') (t : FairTree G) (S : G) (V V' : ℝ) :
    (pushTree J t).mean (fun S => ‖S‖) (fun Z _ => ‖Z‖) (J S) V' = t.mean (fun S => ‖S‖) (fun Z _ => ‖J Z‖) S V := by
  induction t generalizing S V V' with
  | leaf => rfl
  | node y t s iht ihs =>
    simp only [pushTree, FairTree.mean_node, ← map_add, ← map_sub]
    rw [iht _ (V + ‖y‖ ^ 2), ihs _ (V + ‖y‖ ^ 2)]

/-- If no step increases, neither does the clock. -/
theorem mean_pushTree_clock (J : G →+ G') (hJ : ∀ y, ‖J y‖ ≤ ‖y‖) (t : FairTree G) (S : G) (S' : G') {V V' : ℝ}
    (hV : V' ≤ V) : (pushTree J t).mean (fun S => ‖S‖) (fun _ τ => √τ) S' V'
      ≤ t.mean (fun S => ‖S‖) (fun _ τ => √τ) S V := by
  induction t generalizing S S' V V' with
  | leaf => exact sqrt_le_sqrt hV
  | node y t s iht ihs =>
    have h1 : V' + ‖J y‖ ^ 2 ≤ V + ‖y‖ ^ 2 := add_le_add hV (pow_le_pow_left₀ (norm_nonneg _) (hJ y) 2)
    simp only [pushTree, FairTree.mean_node]
    linarith [iht (S + y) (S' + J y) h1, ihs (S - y) (S' - J y) h1]

theorem tendsto_mean {φ : ℕ → G → ℝ} {ψ : G → ℝ} (h : ∀ Z, Tendsto (fun n => φ n Z) atTop (𝓝 (ψ Z))) (t : FairTree G)
    (S : G) (V : ℝ) : Tendsto (fun n => t.mean (fun S => ‖S‖) (fun Z _ => φ n Z) S V) atTop
      (𝓝 (t.mean (fun S => ‖S‖) (fun Z _ => ψ Z) S V)) := by
  induction t generalizing S V with
  | leaf => exact h S
  | node y t s iht ihs => exact ((iht _ _).add (ihs _ _)).div_const 2

end Tree

section Approx

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem price_nonneg : 0 ≤ price X := by
  rw [price_eq_martingaleConst]
  exact le_iInf₂ fun C hC => EReal.coe_nonneg.2 hC.1

/-- A bound of the price is a bound of the trees. -/
theorem treeBound_of_price_le {C : ℝ} (h : price X ≤ (C : EReal)) :
    TreeBound (fun S : StrongDual ℝ X => ‖S‖) (fun S => ‖S‖) C := fun t => by
  have hd : 0 ≤ t.mean (fun S => ‖S‖) (fun _ V => √V) 0 0 := by
    have := t.mean_mono (N := fun S => ‖S‖) (φ := fun _ _ => 0) (ψ := fun _ V => √V) (V := 0)
      (fun _ τ _ => sqrt_nonneg τ) 0
    rwa [t.mean_const] at this
  refine ge_of_tendsto (((continuous_mul_const _).tendsto C).mono_left (nhdsWithin_le_nhds (s := Set.Ioi C)))
    (eventually_nhdsWithin_of_forall fun D (hD : C < D) => ?_)
  have h1 := h.trans_lt (EReal.coe_lt_coe_iff.2 hD)
  rw [price_eq_martingaleConst] at h1
  simp only [martingaleConst, iInf_lt_iff, EReal.coe_lt_coe_iff] at h1
  obtain ⟨C', hC', h2⟩ := h1
  exact (hC'.2 t).trans (mul_le_mul_of_nonneg_right h2.le hd)

variable {Z : ℕ → Type*} [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  {i : ∀ n, Z n →L[ℝ] X} {P : ∀ n, X →L[ℝ] Z n}

/-- The norms of the restrictions of a form tend to its norm. -/
theorem tendsto_norm_comp (hi : ∀ n z, ‖i n z‖ ≤ ‖z‖) (hP : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hiP : ∀ x, Tendsto (fun n => i n (P n x)) atTop (𝓝 x)) (f : StrongDual ℝ X) :
    Tendsto (fun n => ‖f.comp (i n)‖) atTop (𝓝 ‖f‖) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n =>
    (norm_comp_le_of_contraction f (hi n)).trans_lt ha⟩
  rcases lt_or_ge a 0 with ha0 | ha0
  · exact Eventually.of_forall fun n => ha0.trans_le (norm_nonneg _)
  obtain ⟨x, hx⟩ := f.exists_mul_lt_of_lt_opNorm ha0 ha
  filter_upwards [(((f.continuous.tendsto x).comp (hiP x)).norm).eventually (lt_mem_nhds hx)] with n hn
  by_contra hlt
  have h1 := (f.comp (i n)).le_opNorm (P n x)
  have h2 := mul_le_mul (not_lt.1 hlt) (hP n x) (norm_nonneg _) ha0
  exact absurd hn (not_lt.2 (h1.trans h2))

/-- If projections of norm `1` tend to the identity, a bound of the prices of their ranges is a bound of the price. -/
theorem price_le_of_approx (hi : ∀ n z, ‖i n z‖ ≤ ‖z‖) (hP : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hiP : ∀ x, Tendsto (fun n => i n (P n x)) atTop (𝓝 x)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n, price (Z n) ≤ (C : EReal)) : price X ≤ (C : EReal) := by
  rw [price_eq_martingaleConst]
  refine iInf₂_le C ⟨hC0, fun t => le_of_tendsto' (tendsto_mean (tendsto_norm_comp hi hP hiP) t 0 0) fun n => ?_⟩
  let J : StrongDual ℝ X →+ StrongDual ℝ (Z n) :=
    { toFun := fun f => f.comp (i n), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 := treeBound_of_price_le (hC n) (pushTree J t)
  have h2 := mean_pushTree J t 0 0 0
  rw [map_zero] at h2
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (mean_pushTree_clock J (fun f => norm_comp_le_of_contraction f (hi n)) t 0 0 le_rfl) hC0)

end Approx

/-! ## `ℓ_p^n` in `ℓ_p` -/

section Ell

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)

/-- `ℓ_p^n` in `ℓ_p`, by zeros after the first `n` coordinates. -/
noncomputable def ellIncl : (PiLp p fun _ : Fin n => ℝ) →L[ℝ] Ell p :=
  ∑ j : Fin n, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) p j).comp (PiLp.proj p (fun _ : Fin n => ℝ) j)

/-- The first `n` coordinates. -/
noncomputable def ellRestr : Ell p →L[ℝ] PiLp p fun _ : Fin n => ℝ :=
  (PiLp.continuousLinearEquiv p ℝ fun _ : Fin n => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin n => lp.evalCLM ℝ (fun _ : ℕ => ℝ) p j)

variable {p n}

theorem ellRestr_apply (x : Ell p) (j : Fin n) : ellRestr p n x j = x j := rfl

theorem ellIncl_eq (w : PiLp p fun _ : Fin n => ℝ) :
    ellIncl p n w = ∑ k ∈ Finset.range n, lp.single p k (if h : k < n then w ⟨k, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => (lp.single p k (if h : k < n then w ⟨k, h⟩ else 0) : Ell p)), ellIncl,
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem ellIncl_apply (w : PiLp p fun _ : Fin n => ℝ) (k : ℕ) :
    ellIncl p n w k = if h : k < n then w ⟨k, h⟩ else 0 := by
  rw [ellIncl_eq, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range]
  split_ifs <;> rfl

theorem norm_ellIncl_le (w : PiLp p fun _ : Fin n => ℝ) : ‖ellIncl p n w‖ ≤ ‖w‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · refine lp.norm_le_of_forall_le (norm_nonneg w) fun k => ?_
    rw [ellIncl_apply]
    split_ifs
    · exact PiLp.norm_apply_le w _
    · simp
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    refine (rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hP).1 (le_of_eq ?_)
    rw [ellIncl_eq, lp.norm_sum_single hP, PiLp.norm_eq_sum hP, ← rpow_mul (by positivity),
      one_div_mul_cancel hP.ne', rpow_one, ← Fin.sum_univ_eq_sum_range
        (fun k => ‖(if h : k < n then w ⟨k, h⟩ else 0 : ℝ)‖ ^ p.toReal)]
    exact Finset.sum_congr rfl fun j _ => by simp

theorem norm_ellRestr_le (x : Ell p) : ‖ellRestr p n x‖ ≤ ‖x‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [← PiLp.norm_ofLp]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => lp.norm_apply_le_norm ENNReal.top_ne_zero x j
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    refine (rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hP).1 ?_
    rw [PiLp.norm_eq_sum hP, ← rpow_mul (by positivity), one_div_mul_cancel hP.ne', rpow_one]
    simp only [ellRestr_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => ‖x k‖ ^ p.toReal)]
    exact lp.sum_rpow_le_norm_rpow hP x _

theorem ellRestr_ellIncl (w : PiLp p fun _ : Fin n => ℝ) : ellRestr p n (ellIncl p n w) = w := by
  ext j
  rw [ellRestr_apply, ellIncl_apply, dite_eq_left j.2]

theorem tendsto_ellIncl_ellRestr (hp : p ≠ ⊤) (x : Ell p) :
    Tendsto (fun n => ellIncl p n (ellRestr p n x)) atTop (𝓝 x) := by
  refine (lp.hasSum_single hp x).tendsto_sum_nat.congr fun n => ?_
  rw [ellIncl_eq]
  exact Finset.sum_congr rfl fun k hk => by rw [dite_eq_left (Finset.mem_range.1 hk), ellRestr_apply]

end Ell

theorem price_ellFin_mono (p : ℝ≥0∞) [Fact (1 ≤ p)] : Monotone fun n : ℕ => price (PiLp p fun _ : Fin n => ℝ) :=
  fun n m hnm => price_le_of_retract ((ellRestr p m).comp (ellIncl p n)) ((ellRestr p n).comp (ellIncl p m))
    (fun _ => (norm_ellRestr_le _).trans (norm_ellIncl_le _)) (fun _ => (norm_ellRestr_le _).trans (norm_ellIncl_le _))
    fun w => by
      ext j
      change ellRestr p n (ellIncl p m (ellRestr p m (ellIncl p n w))) j = w j
      rw [ellRestr_apply, ellIncl_apply, dite_eq_left (j.2.trans_le hnm), ellRestr_apply, ellIncl_apply,
        dite_eq_left j.2]

theorem price_ellFin_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : price (PiLp p fun _ : Fin n => ℝ) ≤ price (Ell p) :=
  price_le_of_retract (ellIncl p n) (ellRestr p n) norm_ellIncl_le norm_ellRestr_le ellRestr_ellIncl

/-- The `n` coordinate forms bound the price of `ℓ_∞^n` from below by `√n`. -/
theorem sqrt_le_of_price_ellFin_top {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : price (PiLp ⊤ fun _ : Fin n => ℝ) ≤ (C : EReal)) : √n ≤ C := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := le_of_signs hC0 (treeBound_of_price_le hC)
    (fun t => (lp.evalCLM ℝ (fun _ : ℕ => ℝ) ⊤ t).comp (ellIncl ⊤ n))
    (fun t => (norm_comp_le_of_contraction _ norm_ellIncl_le).trans (norm_evalCLM_le t)) n (r := n) fun ε hε => ?_
  · refine le_of_mul_le_mul_right ?_ (sqrt_pos.2 hn0)
    rwa [mul_self_sqrt hn0.le]
  · have h2 := coord_signs (p := ⊤) n hn hε
    rw [ENNReal.toReal_top, div_zero, sub_zero, rpow_one] at h2
    refine h2.trans (le_trans (le_of_eq (congrArg norm ?_)) (norm_comp_le_of_contraction _ (norm_ellRestr_le (n := n))))
    ext x
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply]
    refine Finset.sum_congr rfl fun t ht => congrArg (ε t • ·) ?_
    change x t = ellIncl ⊤ n (ellRestr ⊤ n x) t
    rw [ellIncl_apply, dite_eq_left (Finset.mem_range.1 ht), ellRestr_apply]

theorem price_ellFin_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Tendsto (fun n : ℕ => price (PiLp p fun _ : Fin n => ℝ)) atTop (𝓝 (price (Ell p))) := by
  have h1 := tendsto_atTop_iSup (price_ellFin_mono p)
  have h2 : ⨆ n : ℕ, price (PiLp p fun _ : Fin n => ℝ) = price (Ell p) := by
    refine le_antisymm (iSup_le (price_ellFin_le p)) (EReal.le_of_forall_lt_iff_le.1 fun C hC => ?_)
    have hC' : ∀ n : ℕ, price (PiLp p fun _ : Fin n => ℝ) ≤ (C : EReal) := fun n =>
      (le_iSup (fun n : ℕ => price (PiLp p fun _ : Fin n => ℝ)) n).trans hC.le
    have hC0 : 0 ≤ C := EReal.coe_nonneg.1 (price_nonneg.trans (hC' 0))
    rcases eq_or_ne p ⊤ with rfl | hp
    · exfalso
      obtain ⟨n, h3⟩ := exists_nat_gt (C ^ 2)
      have hn0 : (0 : ℝ) < n := (sq_nonneg C).trans_lt h3
      have h4 := sqrt_le_of_price_ellFin_top (by exact_mod_cast hn0) hC0 (hC' n)
      exact absurd h3 (not_lt.2 ((sqrt_le_left hC0).1 h4))
    · exact price_le_of_approx (i := ellIncl p) (P := ellRestr p) (fun _ => norm_ellIncl_le) (fun _ => norm_ellRestr_le)
        (tendsto_ellIncl_ellRestr hp) hC0 hC'
  rwa [h2] at h1

end HorizonPrices
