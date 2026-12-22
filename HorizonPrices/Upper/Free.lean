/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Potential

@[expose] public section

/-!
# A bound on the price from a potential that is not invariant under constants

The variables are the coordinates of the point `z` that the learner lowers. For the cost `1_A` the step goes in the
direction `2 1_A + c (1, ..., 1)`: the term `max_i (√w y_i - S_i)` grows by `c`, and the sum of the weights is `1`, so `c` is free
and may depend on `y` and `A`. All the conditions are on the ball `|y_i| ≤ r` of the sup norm.
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter UnknownHorizon Metric
open scoped Topology

namespace HorizonPrices

variable {k : ℕ} {Ψ : (Fin k → ℝ) → ℝ} {r P : ℝ}

theorem mem_cube (hr : 0 < r) {y : Fin k → ℝ} : y ∈ closedBall (0 : Fin k → ℝ) r ↔ ∀ i, -r ≤ y i ∧ y i ≤ r := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
  exact forall_congr' fun i => by rw [Real.norm_eq_abs, abs_le]

theorem mem_cube' (hr : 0 < r) {y : Fin k → ℝ} : y ∈ ball (0 : Fin k → ℝ) r ↔ ∀ i, -r < y i ∧ y i < r := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
  exact forall_congr' fun i => by rw [Real.norm_eq_abs, abs_lt]

/-- The direction of the step for the cost `1_A`. -/
noncomputable def dir (c : Finset (Fin k) → (Fin k → ℝ) → ℝ) (A : Finset (Fin k)) (y : Fin k → ℝ) : Fin k → ℝ :=
  fun i => 2 * one A i + c A y

theorem continuous_dir {c : Finset (Fin k) → (Fin k → ℝ) → ℝ} (hc : ∀ A, Continuous (c A)) (A : Finset (Fin k)) :
    Continuous (dir c A) := continuous_pi fun _ => continuous_const.add (hc A)

/-! ## Uniformity in the clock -/

/-- The path of a step, with `ε = 1 / √w`. -/
noncomputable def arc (y v : Fin k → ℝ) (ε s : ℝ) : Fin k → ℝ := (√(1 + (s * ε) ^ 2))⁻¹ • (y + (s * ε) • v)

theorem arc_zero (y v : Fin k → ℝ) (s : ℝ) : arc y v 0 s = y := by simp [arc]

theorem path_eq_arc (y v : Fin k → ℝ) {w : ℝ} (hw : 0 < w) (s : ℝ) : path (√w • y) v w s = arc y v (√w)⁻¹ s := by
  have hσ : √w ≠ 0 := (sqrt_pos.2 hw).ne'
  have e : √(w + s ^ 2) = √w * √(1 + (s * (√w)⁻¹) ^ 2) := by
    rw [← sqrt_mul hw.le]
    congr 1
    rw [mul_pow, inv_pow, sq_sqrt hw.le]
    field_simp
  rw [path, arc, e, mul_inv, mul_comm (√w)⁻¹, mul_smul, smul_add, smul_smul, inv_mul_cancel₀ hσ, one_smul, smul_smul,
    mul_comm (√w)⁻¹ s]

theorem continuous_arc {v : (Fin k → ℝ) → Fin k → ℝ} (hv : Continuous v) :
    Continuous fun x : ℝ × (Fin k → ℝ) × ℝ => arc x.2.1 (v x.2.1) x.1 x.2.2 := by
  have h1 : Continuous fun x : ℝ × (Fin k → ℝ) × ℝ => √(1 + (x.2.2 * x.1) ^ 2) := by fun_prop
  have h2 : Continuous fun x : ℝ × (Fin k → ℝ) × ℝ => x.2.1 + (x.2.2 * x.1) • v x.2.1 :=
    (continuous_fst.comp continuous_snd).add
      (((continuous_snd.comp continuous_snd).mul continuous_fst).smul (hv.comp (continuous_fst.comp continuous_snd)))
  exact (h1.inv₀ fun x => (sqrt_pos.2 (by positivity)).ne').smul h2

/-- From some clock on, a step from a point of a compact set stays in the ball, and what `step_potential` asks holds on it. -/
theorem exists_clock (hΨ : ContDiff ℝ 2 Ψ) {c : Finset (Fin k) → (Fin k → ℝ) → ℝ} (hc : ∀ A, Continuous (c A))
    {S : Set (Fin k → ℝ)} (hS : IsCompact S) (hSr : S ⊆ ball 0 r)
    (h1 : ∀ y ∈ S, ∀ A, fderiv ℝ (fderiv ℝ Ψ) y (dir c A y) (dir c A y) < euler Ψ y) :
    ∃ w₀ K : ℝ, 2 ≤ w₀ ∧ 0 ≤ K ∧ ∀ w, w₀ ≤ w → ∀ y ∈ S, ∀ A,
      path (√w • y) (dir c A y) w 1 ∈ ball (0 : Fin k → ℝ) r ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
        fderiv ℝ (fderiv ℝ Ψ) (path (√w • y) (dir c A y) w s) (dir c A y) (dir c A y)
          ≤ euler Ψ (path (√w • y) (dir c A y) w s)
        ∧ |euler Ψ (path (√w • y) (dir c A y) w s)| ≤ K
        ∧ |fderiv ℝ (fderiv ℝ Ψ) (path (√w • y) (dir c A y) w s) (path (√w • y) (dir c A y) w s)
            (path (√w • y) (dir c A y) w s)| ≤ K
        ∧ |fderiv ℝ (fderiv ℝ Ψ) (path (√w • y) (dir c A y) w s) (path (√w • y) (dir c A y) w s) (dir c A y)| ≤ K
        ∧ |fderiv ℝ (fderiv ℝ Ψ) (path (√w • y) (dir c A y) w s) (dir c A y) (path (√w • y) (dir c A y) w s)| ≤ K := by
  have c1 : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv (by norm_num)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ Ψ)) := (hΨ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have ce : Continuous (euler Ψ) := (c1.clm_apply continuous_id).sub hΨ.continuous
  have cv := fun A => continuous_dir hc A
  let X := ℝ × (Fin k → ℝ) × ℝ
  let p : Finset (Fin k) → X → Fin k → ℝ := fun A x => arc x.2.1 (dir c A x.2.1) x.1 x.2.2
  let v : Finset (Fin k) → X → Fin k → ℝ := fun A x => dir c A x.2.1
  have hp : ∀ A, Continuous (p A) := fun A => continuous_arc (cv A)
  have hv : ∀ A, Continuous (v A) := fun A => (cv A).comp (continuous_fst.comp continuous_snd)
  -- the room at `ε = 0` stays for small `ε`
  have cH : ∀ A, Continuous fun x : X => euler Ψ (p A x) - fderiv ℝ (fderiv ℝ Ψ) (p A x) (v A x) (v A x) := fun A =>
    (ce.comp (hp A)).sub (((c2.comp (hp A)).clm_apply (hv A)).clm_apply (hv A))
  have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ A, ∀ z ∈ S ×ˢ Set.Icc (0 : ℝ) 1,
      0 < euler Ψ (p A (ε, z)) - fderiv ℝ (fderiv ℝ Ψ) (p A (ε, z)) (v A (ε, z)) (v A (ε, z)) :=
    eventually_all.2 fun A => (hS.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z hz =>
      (isOpen_lt continuous_const (cH A)).mem_nhds (by
        have h2 := h1 z.1 hz.1 A
        simp only [Set.mem_ofPred_eq, p, v, arc_zero]
        linarith)
  have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ A, ∀ z ∈ S ×ˢ Set.Icc (0 : ℝ) 1, p A (ε, z) ∈ ball (0 : Fin k → ℝ) r :=
    eventually_all.2 fun A => (hS.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z hz =>
      (isOpen_ball.preimage (hp A)).mem_nhds (by
        have h2 := hSr hz.1
        simp only [Set.mem_preimage, p, arc_zero]
        exact h2)
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  -- one constant
  have cB : Continuous fun x : X => ∑ A, (|euler Ψ (p A x)| + |fderiv ℝ (fderiv ℝ Ψ) (p A x) (p A x) (p A x)|
      + |fderiv ℝ (fderiv ℝ Ψ) (p A x) (p A x) (v A x)| + |fderiv ℝ (fderiv ℝ Ψ) (p A x) (v A x) (p A x)|) :=
    continuous_finsetSum _ fun A _ => (((ce.comp (hp A)).abs.add
      (((c2.comp (hp A)).clm_apply (hp A)).clm_apply (hp A)).abs).add
      (((c2.comp (hp A)).clm_apply (hp A)).clm_apply (hv A)).abs).add
      (((c2.comp (hp A)).clm_apply (hv A)).clm_apply (hp A)).abs
  obtain ⟨K, hK⟩ := ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod
    (hS.prod (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))).exists_bound_of_continuousOn cB.continuousOn
  refine ⟨2 + (1 / ε₀) ^ 2, max K 0, by linarith [sq_nonneg (1 / ε₀)], le_max_right _ _, fun w hw y hy A => ?_⟩
  have hw0 : 0 < w := by linarith [sq_nonneg (1 / ε₀)]
  have hσ : 0 < √w := sqrt_pos.2 hw0
  have hσ1 : 1 ≤ √w := one_le_sqrt.2 (by linarith [sq_nonneg (1 / ε₀)])
  have hd : dist (√w)⁻¹ 0 < ε₀ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ), inv_lt_comm₀ hσ hε₀, ← one_div]
    exact lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨g1, g2⟩ := hε hd
  refine ⟨?_, fun s hs => ?_⟩
  · rw [path_eq_arc _ _ hw0]
    exact g2 A (y, 1) ⟨hy, zero_le_one, le_rfl⟩
  · rw [path_eq_arc _ _ hw0]
    have h2 := g1 A (y, s) ⟨hy, hs⟩
    have h3 := (le_abs_self _).trans ((hK ((√w)⁻¹, y, s) ⟨⟨(inv_pos.2 hσ).le, inv_le_one_of_one_le₀ hσ1⟩, hy, hs⟩).trans
      (le_max_left K 0))
    have h4 := (single_le_sum (fun A _ => by positivity) (mem_univ A)).trans h3
    change 0 < euler Ψ (arc y (dir c A y) (√w)⁻¹ s) - fderiv ℝ (fderiv ℝ Ψ) (arc y (dir c A y) (√w)⁻¹ s) (dir c A y) (dir c A y)
      at h2
    simp only [p, v] at h4
    generalize arc y (dir c A y) (√w)⁻¹ s = q at h2 h4 ⊢
    have b1 := abs_nonneg (euler Ψ q)
    have b2 := abs_nonneg (fderiv ℝ (fderiv ℝ Ψ) q q q)
    have b3 := abs_nonneg (fderiv ℝ (fderiv ℝ Ψ) q q (dir c A y))
    have b4 := abs_nonneg (fderiv ℝ (fderiv ℝ Ψ) q (dir c A y) q)
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## The minimizer -/

/-- What the learner minimizes over the ball. -/
noncomputable def costFree (Ψ : (Fin k → ℝ) → ℝ) (S : Fin k → ℝ) (w : ℝ) (y : Fin k → ℝ) : ℝ :=
  top (√w • y - S) + √w * Ψ y

/-- The weights of the learner. -/
noncomputable def grad (Ψ : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) (i : Fin k) : ℝ := -fderiv ℝ Ψ y (Pi.single i 1)

theorem sum_grad_mul (y v : Fin k → ℝ) : ∑ i, grad Ψ y i * v i = -fderiv ℝ Ψ y v := by
  have h := sum_play_mul (f := Ψ) y v
  have e : ∀ i, play Ψ y i * v i = v i / k + grad Ψ y i * v i := fun i => by rw [play, grad]; ring
  simp only [e, sum_add_distrib, ← sum_div] at h
  linarith

section Min

variable [NeZero k]

theorem exists_minimizer_free (hr : 0 < r) (hΨ : ContDiff ℝ 2 Ψ) (S : Fin k → ℝ) (w : ℝ) :
    ∃ y ∈ closedBall (0 : Fin k → ℝ) r, ∀ y' ∈ closedBall (0 : Fin k → ℝ) r, costFree Ψ S w y ≤ costFree Ψ S w y' :=
  (isCompact_closedBall (0 : Fin k → ℝ) r).exists_isMinOn ⟨0, mem_closedBall_self hr.le⟩
    ((UnknownHorizon.continuous_top.comp ((continuous_id.const_smul √w).sub continuous_const)).add
      (continuous_const.mul hΨ.continuous)).continuousOn

variable {S y : Fin k → ℝ} {w : ℝ} (hr : 0 < r) (hΨ : ContDiff ℝ 2 Ψ) (hw : 0 < w) (hy : y ∈ closedBall (0 : Fin k → ℝ) r)
  (hmin : ∀ y' ∈ closedBall (0 : Fin k → ℝ) r, costFree Ψ S w y ≤ costFree Ψ S w y')
include hΨ hw hmin

/-- The minimum along a direction that stays in the ball. -/
theorem grad_mul_le_top {d : Fin k → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ t ∈ Set.Ioc (0 : ℝ) ε, y + t • d ∈ closedBall (0 : Fin k → ℝ) r) : ∑ i, grad Ψ y i * d i ≤ top d := by
  have hσ : 0 < √w := sqrt_pos.2 hw
  have h1 := ((hΨ.differentiable (by norm_num)) y).hasFDerivAt.hasLineDerivAt d
  have h3 : Tendsto (fun t : ℝ => t⁻¹ • (Ψ (y + (0 + t) • d) - Ψ (y + (0 : ℝ) • d))) (𝓝[>] 0) (𝓝 (fderiv ℝ Ψ y d)) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  rw [sum_grad_mul, neg_le]
  refine ge_of_tendsto h3 ?_
  filter_upwards [Ioc_mem_nhdsGT hε] with t ht
  have h5 := hmin _ (hd t ht)
  have h6 : top (√w • (y + t • d) - S) ≤ top (√w • y - S) + √w * (t * top d) := top_le fun j => by
    have e1 := UnknownHorizon.le_top (√w • y - S) j
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (UnknownHorizon.le_top d j) ht.1.le) hσ.le
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at e1 ⊢
    linarith
  rw [costFree, costFree] at h5
  have h8 : Ψ y ≤ t * top d + Ψ (y + t • d) := le_of_mul_le_mul_left (by linarith) hσ
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht.1]
  linarith

variable (h3 : ∀ y ∈ closedBall (0 : Fin k → ℝ) r, ∀ i, y i = r → 0 < fderiv ℝ Ψ y (Pi.single i 1))
  (h4 : ∀ y ∈ closedBall (0 : Fin k → ℝ) r, ∀ i, y i = -r → fderiv ℝ Ψ y (Pi.single i 1) < -1)
include hr hy h3 h4

/-- The weights are in the simplex: from the maximum, in the directions `-e_i` and `±(1, ..., 1)`. -/
theorem grad_mem : grad Ψ y ∈ stdSimplex ℝ (Fin k) := by
  have hy' := (mem_cube hr).1 hy
  have hpos : ∀ i, 0 ≤ grad Ψ y i := fun i => by
    rcases eq_or_lt_of_le (hy' i).1 with h | h
    · have := h4 y hy i h.symm
      rw [grad]
      linarith
    · have h5 := grad_mul_le_top hΨ hw hmin (d := Pi.single i (-1)) (ε := y i + r) (by linarith) fun t ht =>
        (mem_cube hr).2 fun j => by
          have := hy' j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rcases eq_or_ne j i with rfl | hj
          · rw [Pi.single_eq_same]
            constructor <;> linarith [ht.1, ht.2]
          · rw [Pi.single_eq_of_ne hj, mul_zero, add_zero]
            exact this
      have h6 : top (Pi.single i (-1) : Fin k → ℝ) ≤ 0 := top_le fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) fun h => absurd (mem_univ i) h,
        Pi.single_eq_same] at h5
      linarith
  have hlt : ∀ i, y i < r := fun i => lt_of_le_of_ne (hy' i).2 fun h => by
    have h5 := h3 y hy i h
    have h6 := hpos i
    rw [grad] at h6
    linarith
  have hle : ∑ i, grad Ψ y i ≤ 1 := by
    obtain ⟨a, ha⟩ := Finite.exists_max y
    have h5 := grad_mul_le_top hΨ hw hmin (d := fun _ => 1) (ε := r - y a) (by linarith [hlt a]) fun t ht =>
      (mem_cube hr).2 fun j => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        constructor <;> linarith [ht.1, ht.2, ha j, (hy' j).1]
    simp only [mul_one] at h5
    exact h5.trans (top_le fun _ => le_rfl)
  have hgt : ∀ i, -r < y i := fun i => lt_of_le_of_ne (hy' i).1 fun h => by
    have h5 := h4 y hy i h.symm
    have h6 := (single_le_sum (fun j _ => hpos j) (mem_univ i)).trans hle
    rw [grad] at h6
    linarith
  refine ⟨hpos, le_antisymm hle ?_⟩
  obtain ⟨a, ha⟩ := Finite.exists_min y
  have h5 := grad_mul_le_top hΨ hw hmin (d := fun _ => -1) (ε := y a + r) (by linarith [hgt a]) fun t ht =>
    (mem_cube hr).2 fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> linarith [ht.1, ht.2, ha j, (hy' j).2]
  have h6 : top (fun _ => -1 : Fin k → ℝ) ≤ -1 := top_le fun _ => le_rfl
  simp only [mul_neg, mul_one, sum_neg_distrib] at h5
  linarith

end Min

/-! ## The theorem -/

theorem expertPrice_le_of_free [NeZero k] (hr : 0 < r) (hΨ : ContDiff ℝ 2 Ψ)
    {c : Finset (Fin k) → (Fin k → ℝ) → ℝ} (hc : ∀ A, Continuous (c A))
    (h1 : ∀ y ∈ closedBall (0 : Fin k → ℝ) r, ∀ A, fderiv ℝ (fderiv ℝ Ψ) y (dir c A y) (dir c A y) < euler Ψ y)
    (h2 : ∀ y ∈ closedBall (0 : Fin k → ℝ) r, ∀ i, -y i - P ≤ Ψ y)
    (h3 : ∀ y ∈ closedBall (0 : Fin k → ℝ) r, ∀ i, y i = r → 0 < fderiv ℝ Ψ y (Pi.single i 1))
    (h4 : ∀ y ∈ closedBall (0 : Fin k → ℝ) r, ∀ i, y i = -r → fderiv ℝ Ψ y (Pi.single i 1) < -1) :
    expertPrice k ≤ ((P / 2 : ℝ) : EReal) := by
  have cg : Continuous (grad Ψ) :=
    continuous_pi fun i => ((hΨ.continuous_fderiv (by norm_num)).clm_apply continuous_const).neg
  -- the points where the weights are in the simplex
  set S : Set (Fin k → ℝ) := closedBall 0 r ∩ grad Ψ ⁻¹' stdSimplex ℝ (Fin k) with hS
  have hSc : IsCompact S := (isCompact_closedBall _ _).inter_right ((isClosed_stdSimplex ℝ (Fin k)).preimage cg)
  have hSb : S ⊆ ball 0 r := fun y hy => (mem_cube' hr).2 fun i => by
    have h5 := (mem_cube hr).1 hy.1 i
    have h6 : 0 ≤ grad Ψ y i := hy.2.1 i
    have h7 : grad Ψ y i ≤ 1 := by
      rw [← hy.2.2]
      exact single_le_sum (fun j _ => hy.2.1 j) (mem_univ i)
    rw [grad] at h6 h7
    exact ⟨lt_of_le_of_ne h5.1 fun h => by linarith [h4 y hy.1 i h.symm],
      lt_of_le_of_ne h5.2 fun h => by linarith [h3 y hy.1 i h]⟩
  obtain ⟨w₀, K, hw₀, hK, hstep⟩ := exists_clock hΨ hc hSc hSb fun y hy => h1 y hy.1
  have hwt : ∀ t : ℕ, w₀ ≤ w₀ + t := fun t => by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  choose Y hYr hYmin using fun (t : ℕ) (L : Fin k → ℝ) => exists_minimizer_free hr hΨ ((2 : ℝ) • L) (w₀ + t)
  have hYS : ∀ t L, Y t L ∈ S := fun t L =>
    ⟨hYr t L, grad_mem hr hΨ (by linarith [hwt t]) (hYr t L) (hYmin t L) h3 h4⟩
  obtain ⟨p, hp, hreg⟩ := exists_learner (q := fun t L => grad Ψ (Y t L))
    (F := fun t L => costFree Ψ ((2 : ℝ) • L) (w₀ + t) (Y t L) / 2) (κ := fun t => K / (w₀ + t))
    (b := fun t => P / 2 * √(w₀ + t)) (fun t L => (hYS t L).2)
    (fun t L A => by
      have hw := hwt t
      set w := w₀ + (t : ℝ) with hwdef
      set y := Y t L with hydef
      have hw1 : 1 ≤ w := by linarith
      obtain ⟨g1, g2⟩ := hstep w hw y (hYS t L) A
      have h5 := step_potential hΨ (z := √w • y) (v := dir c A y) hw1 (fun s hs => (g2 s hs).1) fun s hs => (g2 s hs).2
      have h6 := hYmin (t + 1) (L + one A) _ (ball_subset_closedBall g1)
      have e : w₀ + ((t + 1 : ℕ) : ℝ) = w + 1 := by push_cast; ring
      have hσ : √w ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
      have hσ' : √(w + 1) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
      have e0 : (√w)⁻¹ • √w • y = y := by rw [smul_smul, inv_mul_cancel₀ hσ, one_smul]
      have e1 : √(w + 1) • path (√w • y) (dir c A y) w 1 - (2 : ℝ) • (L + one A)
          = fun i => (√w • y - (2 : ℝ) • L) i + c A y := by
        rw [path_one, smul_smul, mul_inv_cancel₀ hσ', one_smul]
        funext i
        simp only [dir, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have e2 : fderiv ℝ Ψ y (dir c A y) = -(2 * ∑ i, grad Ψ y i * one A i) - c A y := by
        have h7 := sum_grad_mul (Ψ := Ψ) y (dir c A y)
        have h8 : ∑ i, grad Ψ y i * dir c A y i = 2 * ∑ i, grad Ψ y i * one A i + c A y := by
          rw [mul_sum, ← one_mul (c A y), ← (hYS t L).2.2, sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by rw [dir]; ring
        linarith
      rw [e0, ← path_one, e2] at h5
      simp only [e] at h6 ⊢
      have e4 : costFree Ψ ((2 : ℝ) • (L + one A)) (w + 1) (path (√w • y) (dir c A y) w 1)
          = top (√w • y - (2 : ℝ) • L) + c A y + √(w + 1) * Ψ (path (√w • y) (dir c A y) w 1) := by
        rw [costFree, e1, top_add_const]
      rw [e4] at h6
      have e5 : costFree Ψ ((2 : ℝ) • L) w y = top (√w • y - (2 : ℝ) • L) + √w * Ψ y := rfl
      rw [e5]
      have e3 : 2 * K / w = 2 * (K / w) := mul_div_assoc _ _ _
      rw [e3] at h5
      linarith)
    (fun t L i => by
      have h5 := UnknownHorizon.le_top (√(w₀ + t) • Y t L - (2 : ℝ) • L) i
      have h6 := mul_le_mul_of_nonneg_left (h2 _ (hYr t L) i) (sqrt_nonneg (w₀ + t))
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h5
      simp only [costFree]
      linarith)
  refine expertPrice_le_of_regret (K := K + |costFree Ψ ((2 : ℝ) • (0 : Fin k → ℝ)) (w₀ + (0 : ℕ)) (Y 0 0) / 2| + √w₀ * |P / 2|) hp
    fun ℓ hℓ T => (hreg ℓ hℓ T).trans ?_
  exact (add_le_add_left (add_le_add_left (le_abs_self _) _) _).trans (regret_terms hw₀ hK (abs_nonneg _) T)

end HorizonPrices
