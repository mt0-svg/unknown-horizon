/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Lp.Ell

@[expose] public section

/-!
# No constant is achieved in `ℓ_1`, nor in `ℓ_p` for `p > 2`

If `T` steps of norm at most `1` have every signed sum of norm at least `r`, the
trees give `r ≤ C √T` (`le_of_signs`). In the dual of `ℓ_p`, `p > 2`, the coordinate forms have `r = T^(1 - 1/p)`; in the
dual of `ℓ_1` the forms with the signs of the coordinates of a cube have `r = T`.
-/

open Real Filter Topology UnknownHorizon
open scoped ENNReal

namespace HorizonPrices

section Signs

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The tree with the steps `± y t`, for `t < T`. -/
def signTree (y : ℕ → Y) : ℕ → FairTree Y
  | 0 => .leaf
  | T + 1 => .node (y T) (signTree y T) (signTree y T)

/-- A sequence of signs. -/
def Signs (ε : ℕ → ℝ) : Prop := ∀ t, ε t = 1 ∨ ε t = -1

theorem le_mean_signTree (y : ℕ → Y) {r : ℝ} (T : ℕ) (S : Y) (V : ℝ)
    (h : ∀ ε, Signs ε → r ≤ ‖S + ∑ t ∈ Finset.range T, ε t • y t‖) :
    r ≤ (signTree y T).mean (fun S => ‖S‖) (fun Z _ => ‖Z‖) S V := by
  induction T generalizing S V with
  | zero => simpa [signTree] using h (fun _ => 1) fun _ => Or.inl rfl
  | succ T ih =>
    have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ ε, Signs ε →
        r ≤ ‖S + σ • y T + ∑ t ∈ Finset.range T, ε t • y t‖ := fun σ hσ ε hε => by
      have h1 := h (Function.update ε T σ) fun t => by
        rcases eq_or_ne t T with rfl | ht
        · rw [Function.update_self]; exact hσ
        · rw [Function.update_of_ne ht]; exact hε t
      have e : ∑ t ∈ Finset.range T, Function.update ε T σ t • y t = ∑ t ∈ Finset.range T, ε t • y t :=
        Finset.sum_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_range.1 ht).ne]
      rwa [Finset.sum_range_succ, Function.update_self, e, add_comm (∑ t ∈ Finset.range T, ε t • y t),
        ← add_assoc] at h1
    have h1 := ih (S + y T) (V + ‖y T‖ ^ 2) fun ε hε => by simpa using key 1 (Or.inl rfl) ε hε
    have h2 := ih (S - y T) (V + ‖y T‖ ^ 2) fun ε hε => by
      simpa [sub_eq_add_neg] using key (-1) (Or.inr rfl) ε hε
    rw [signTree, FairTree.mean_node]
    linarith

omit [NormedSpace ℝ Y] in
theorem mean_signTree_clock(y : ℕ → Y) (hy : ∀ t, ‖y t‖ ≤ 1) (T : ℕ) (S : Y) {V : ℝ} (hV : 0 ≤ V) :
    (signTree y T).mean (fun S => ‖S‖) (fun _ τ => √τ) S V ≤ √(V + T) := by
  induction T generalizing S V with
  | zero => simp [signTree]
  | succ T ih =>
    have h1 : V + ‖y T‖ ^ 2 + T ≤ V + (T + 1 : ℕ) := by
      push_cast
      linarith [pow_le_one₀ (n := 2) (norm_nonneg (y T)) (hy T)]
    have h2 := (ih (S + y T) (by positivity : 0 ≤ V + ‖y T‖ ^ 2)).trans (sqrt_le_sqrt h1)
    have h3 := (ih (S - y T) (by positivity : 0 ≤ V + ‖y T‖ ^ 2)).trans (sqrt_le_sqrt h1)
    rw [signTree, FairTree.mean_node]
    linarith

/-- Steps of norm at most `1` with large signed sums. -/
theorem le_of_signs {C r : ℝ} (hC : 0 ≤ C) (hT : TreeBound (fun S : Y => ‖S‖) (fun S => ‖S‖) C) (y : ℕ → Y)
    (hy : ∀ t, ‖y t‖ ≤ 1) (T : ℕ) (h : ∀ ε, Signs ε → r ≤ ‖∑ t ∈ Finset.range T, ε t • y t‖) : r ≤ C * √T := by
  have h1 := le_mean_signTree y T 0 0 fun ε hε => by rw [zero_add]; exact h ε hε
  have h2 := mean_signTree_clock y hy T 0 le_rfl
  rw [zero_add] at h2
  exact h1.trans ((hT _).trans (mul_le_mul_of_nonneg_left h2 hC))

end Signs

/-- If `T` steps in the dual can have all their signed sums of norm at least `T^(1 - a)` with `a < 1/2`, for every `T`,
no constant is achieved. -/
theorem price_eq_top {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : ℝ} (ha : a < 1 / 2)
    (h : ∀ T : ℕ, 1 ≤ T → ∃ y : ℕ → StrongDual ℝ X, (∀ t, ‖y t‖ ≤ 1) ∧
      ∀ ε, Signs ε → (T : ℝ) ^ (1 - a) ≤ ‖∑ t ∈ Finset.range T, ε t • y t‖) : price X = ⊤ := by
  rw [price_eq_martingaleConst, eq_top_iff]
  refine le_iInf₂ fun C hC => ?_
  exfalso
  have hb : 0 < 1 / 2 - a := by linarith
  obtain ⟨T, h1, h2⟩ := ((((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C).and
    (eventually_ge_atTop 1)).exists
  have hT0 : (0 : ℝ) < T := by exact_mod_cast h2
  obtain ⟨y, hy, h3⟩ := h T h2
  have h4 := le_of_signs hC.1 hC.2 y hy T h3
  have e : (T : ℝ) ^ (1 - a) = (T : ℝ) ^ (1 / 2 - a) * √T := by
    rw [sqrt_eq_rpow, ← rpow_add hT0]
    congr 1
    ring
  rw [e] at h4
  have h5 : (T : ℝ) ^ (1 / 2 - a) ≤ C := le_of_mul_le_mul_right h4 (sqrt_pos.2 hT0)
  exact absurd h1 (not_lt.2 h5)

theorem Signs.sq {ε : ℕ → ℝ} (h : Signs ε) (t : ℕ) : ε t * ε t = 1 := by
  rcases h t with h | h <;> rw [h] <;> norm_num

theorem Signs.abs {ε : ℕ → ℝ} (h : Signs ε) (t : ℕ) : |ε t| = 1 := by
  rcases h t with h | h <;> rw [h] <;> norm_num

/-! ## `p > 2`: the coordinate forms -/

theorem coord_signs {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ℕ) (hT : 1 ≤ T) {ε : ℕ → ℝ} (hε : Signs ε) :
    (T : ℝ) ^ (1 - 1 / p.toReal) ≤ ‖∑ t ∈ Finset.range T, ε t • lp.evalCLM ℝ (fun _ : ℕ => ℝ) p t‖ := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  set x : Ell p := ∑ t ∈ Finset.range T, lp.single p t (ε t) with hx
  have hxt : ∀ t, x t = if t ∈ Finset.range T then ε t else 0 := fun t => by
    rw [hx, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_single, Finset.sum_pi_single]
  have hnorm : ‖x‖ ≤ (T : ℝ) ^ (1 / p.toReal) := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · rw [ENNReal.toReal_top, div_zero, rpow_zero]
      refine lp.norm_le_of_forall_le zero_le_one fun t => ?_
      rw [hxt, Real.norm_eq_abs]
      split_ifs
      · exact (hε.abs t).le
      · simp
    · have hP : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
      have h1 := lp.norm_sum_single hP ε (Finset.range T)
      have h2 : ∑ t ∈ Finset.range T, ‖ε t‖ ^ p.toReal = T := by
        simp only [Real.norm_eq_abs, hε.abs, one_rpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← hx, h2] at h1
      rw [← h1, ← rpow_mul (norm_nonneg x), mul_one_div_cancel hP.ne', rpow_one]
  set F := ∑ t ∈ Finset.range T, ε t • lp.evalCLM ℝ (fun _ : ℕ => ℝ) p t with hF
  have hval : F x = T := by
    have h1 : F x = ∑ t ∈ Finset.range T, ε t * x t := by
      rw [hF, _root_.sum_apply]
      exact Finset.sum_congr rfl fun t _ => rfl
    rw [h1, Finset.sum_congr rfl fun t ht => by rw [hxt, ite_eq_left ht, hε.sq t]]
    simp
  have h1 := F.le_opNorm x
  rw [hval, Real.norm_eq_abs, abs_of_pos hT0] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg F))
  refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos hT0 (1 / p.toReal))
  rwa [← rpow_add hT0, sub_add_cancel, rpow_one]

theorem norm_evalCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (t : ℕ) : ‖lp.evalCLM ℝ (fun _ : ℕ => ℝ) p t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' x t

/-! ## `p = 1`: the signs of a cube -/

/-- A form with coefficients in `[-1, 1]` has norm at most `1` on `ℓ_1`. -/
theorem norm_ellForm_one_le {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, |c i| ≤ 1) : ‖ellForm 1 n c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ellForm_apply, Real.norm_eq_abs]
  have h1 := lp.sum_rpow_le_norm_rpow (p := 1) (by simp) x (Finset.range n)
  simp only [ENNReal.toReal_one, rpow_one] at h1
  rw [← Fin.sum_univ_eq_sum_range (fun i => ‖x i‖)] at h1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) h1)
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc i)

theorem exists_cube_signs (T : ℕ) : ∃ y : ℕ → StrongDual ℝ (Ell 1), (∀ t, ‖y t‖ ≤ 1) ∧
    ∀ ε, Signs ε → (T : ℝ) ≤ ‖∑ t ∈ Finset.range T, ε t • y t‖ := by
  let e : (Fin T → Bool) ≃ Fin (2 ^ T) := Fintype.equivFinOfCardEq (by simp)
  let s : ℕ → Fin (2 ^ T) → ℝ := fun t i => bsign (if h : t < T then e.symm i ⟨t, h⟩ else true)
  refine ⟨fun t => ellForm 1 (2 ^ T) (s t), fun t => norm_ellForm_one_le fun i => (abs_bsign _).le, fun ε hε => ?_⟩
  -- the point of the cube with the signs `ε`
  set i₀ := e fun j => decide (ε j = 1) with hi₀
  have hs : ∀ t, t < T → s t i₀ = ε t := fun t ht => by
    have h1 : s t i₀ = bsign (decide (ε t = 1)) := by
      simp only [s, hi₀, dite_eq_left ht, Equiv.symm_apply_apply]
    rw [h1]
    rcases hε t with h | h
    · rw [h]; simp [bsign]
    · rw [h]; norm_num [bsign]
  set x : Ell 1 := lp.single 1 (i₀ : ℕ) (1 : ℝ) with hx
  have hxn : ‖x‖ = 1 := by rw [hx, lp.norm_single zero_lt_one, norm_one]
  have hval : ∀ t, ellForm 1 (2 ^ T) (s t) x = s t i₀ := fun t => by
    rw [ellForm_apply, Finset.sum_eq_single i₀]
    · rw [hx, lp.single_apply_self, mul_one]
    · intro i _ hi
      rw [hx, lp.single_apply_ne _ _ _ (fun h => hi (Fin.ext h)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  set F := ∑ t ∈ Finset.range T, ε t • ellForm 1 (2 ^ T) (s t) with hF
  have h1 : F x = T := by
    have h2 : F x = ∑ t ∈ Finset.range T, ε t * ellForm 1 (2 ^ T) (s t) x := by
      rw [hF, _root_.sum_apply]
      exact Finset.sum_congr rfl fun t _ => rfl
    rw [h2, Finset.sum_congr rfl fun t ht => by rw [hval, hs t (Finset.mem_range.1 ht), hε.sq t]]
    simp
  have h2 := F.le_opNorm x
  rwa [h1, hxn, mul_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg T)] at h2

theorem price_ell_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ 2 < p) : price (Ell p) = ⊤ := by
  rcases hp with rfl | hp
  · refine price_eq_top (a := 0) (by norm_num) fun T _ => ?_
    obtain ⟨y, hy, h⟩ := exists_cube_signs T
    exact ⟨y, hy, fun ε hε => by rw [sub_zero, rpow_one]; exact h ε hε⟩
  · refine price_eq_top (a := 1 / p.toReal) ?_ fun T hT =>
      ⟨fun t => lp.evalCLM ℝ (fun _ : ℕ => ℝ) p t, norm_evalCLM_le, fun ε hε => coord_signs T hT hε⟩
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · have h : 2 < p.toReal := by
        have h := (ENNReal.toReal_lt_toReal (by norm_num) hpt).2 hp
        simpa using h
      exact one_div_lt_one_div_of_lt two_pos h

end HorizonPrices
