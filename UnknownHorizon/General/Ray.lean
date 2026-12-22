/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Compare
public import UnknownHorizon.General.Value
public import UnknownHorizon.Lower.Gain
public import UnknownHorizon.Sup.Lam

@[expose] public section

/-!
# The lower bound for a gain

The value `V` of the trees with steps of any size is homogeneous:
`V(0, W) = -q √W`. If `C` bounds the trees (`TreeBound`), then `V` is above a solution of `f'' - s f' + f = 0` on each ray
(`ray_bound`), and one tree started at `0` with a large clock gives

* `E H(Z) ≤ (C/γ) E N(Z)` for every tree (`TreeBound.mean_le_div`), whence `γ (1 + α) ≤ C`;
* `γ + κ^{3/2}/19 ≤ C` (`TreeBound.defect_le`), `κ` the defect of the parallelogram identity for `N`.
-/

open Real Set Filter Topology

namespace UnknownHorizon

/-- `m < 1` up to `√2`. -/
theorem m_lt_one {b : ℝ} (hb : 0 ≤ b) (hb2 : b ^ 2 ≤ 2) : m b < 1 := by
  refine (lt_lam_iff (by norm_num) hb).1 ?_
  have := lam_one_bounds.1
  nlinarith

/-- `s - m(s)` is a positive solution up to `√2`. -/
theorem sub_m_pos {b s : ℝ} (hb2 : b ^ 2 ≤ 2) (hs : 0 ≤ s) (hsb : s ≤ b) : 0 < -1 * m s + 1 * s := by
  have h1 := m_lt_one hs (by nlinarith)
  rcases le_or_gt s 1 with h | h
  · have h2 : m s < 0 := (m_neg_iff hs).2 (h.trans_lt one_lt_gamma)
    linarith
  · linarith

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {H N : G → ℝ}

/-- The value of the trees with steps of any size. -/
noncomputable def homValue (H N : G → ℝ) (C : ℝ) : G → ℝ → ℝ := treeValue (fun _ => True) H N C

section

variable {C : ℝ} (hG : Gain H N) (hC : 0 ≤ C) (hT : TreeBound H N C)
include hG hC hT

omit hG [Module ℝ G] in
theorem homBound (t : FairTree G) (_ : t.All fun _ => True) (W : ℝ) (hW : 0 ≤ W) :
    t.mean N (fun Z τ => H Z - C * √τ) 0 W ≤ 0 := hT.mean_le hC t hW

theorem homValue_smul {r : ℝ} (hr : 0 < r) (S : G) {W : ℝ} (hW : 0 ≤ W) :
    homValue H N C (r • S) (r ^ 2 * W) = r * homValue H N C S W :=
  treeValue_smul hG (homBound hC hT) (fun _ _ _ => trivial) hr S hW

theorem homValue_eq (S : G) {W : ℝ} (hW : 0 < W) : homValue H N C S W = √W * homValue H N C ((√W)⁻¹ • S) 1 := by
  have hr : 0 < √W := sqrt_pos.2 hW
  rw [← homValue_smul hG hC hT hr _ zero_le_one, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sq_sqrt hW.le, mul_one]

theorem homValue_zero {W : ℝ} (hW : 0 < W) : homValue H N C 0 W = √W * homValue H N C 0 1 := by
  rw [homValue_eq hG hC hT 0 hW, smul_zero]

omit [Module ℝ G] hG in
theorem homValue_zero_nonpos : homValue H N C 0 1 ≤ 0 :=
  treeValue_le fun t _ => hT.mean_le hC t zero_le_one

theorem homValue_mean (t : FairTree G) (S : G) {W : ℝ} (hW : 0 ≤ W) :
    t.mean N (homValue H N C) S W ≤ homValue H N C S W :=
  mean_treeValue_le hG (homBound hC hT) t.all_true S hW

/-- Along a ray, the value less its odd part, in the homogeneous variable. -/
theorem stepAt_ray {u : G} (hu : N u = 1) (a s : ℝ) :
    StepAt (fun s => homValue H N C (s • u) 1 - s * a) s := by
  filter_upwards [self_mem_nhdsWithin] with t _
  have hr : 0 < √(1 + t ^ 2) := by positivity
  have e : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt (by positivity)
  have h1 := treeValue_step (P := fun _ => True) hG (homBound hC hT) (y := t • u) trivial (s • u) zero_le_one
  rw [hG.N_smul, hu, mul_one, sq_abs, ← add_smul, ← sub_smul] at h1
  have key : ∀ z : ℝ, √(1 + t ^ 2) * (homValue H N C ((z / √(1 + t ^ 2)) • u) 1 - z / √(1 + t ^ 2) * a)
      = homValue H N C (z • u) (1 + t ^ 2) - z * a := fun z => by
    have h2 := homValue_smul hG hC hT hr ((z / √(1 + t ^ 2)) • u) zero_le_one
    rw [smul_smul, mul_div_cancel₀ _ hr.ne', e, mul_one] at h2
    rw [mul_sub, ← h2]
    field_simp
  simp only [key]
  have h3 : (homValue H N C ((s + t) • u) (1 + t ^ 2) + homValue H N C ((s - t) • u) (1 + t ^ 2)) / 2
      ≤ homValue H N C (s • u) 1 := h1
  linarith

theorem continuous_ray (u : G) (a : ℝ) : Continuous fun s : ℝ => homValue H N C (s • u) 1 - s * a := by
  refine Continuous.sub ?_ (continuous_id.mul continuous_const)
  have h0 : 0 ≤ 2 * N u := by linarith [hG.N_nonneg u]
  refine (LipschitzWith.of_le_add_mul (Real.toNNReal (2 * N u)) fun s s' => ?_).continuous
  rw [Real.coe_toNNReal _ h0]
  refine (treeValue_lip hG (homBound hC hT) (s • u) (s' • u) zero_le_one).trans ?_
  have := hG.le_two (s • u - s' • u)
  rw [← sub_smul, hG.N_smul] at this
  rw [Real.dist_eq, ← sub_smul]
  unfold homValue
  linarith

/-- The value on a ray, for the clock `1`. -/
theorem ray_bound_one {b : ℝ} (hb : 0 < b) (hb2 : b ^ 2 ≤ 2) {u : G} (hu : N u = 1) {s : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) :
    -homValue H N C 0 1 * m s + (b - C - -homValue H N C 0 1 * m b) / b * s + s * (H u - N u)
      ≤ homValue H N C (s • u) 1 := by
  have h := le_of_step (f := fun s => homValue H N C (s • u) 1 - s * (H u - N u)) (α := 0) (β := b)
    (a := -homValue H N C 0 1) (b := (b - C - -homValue H N C 0 1 * m b) / b) (a' := -1) (b' := 1)
    (continuous_ray hG hC hT u _).continuousOn (fun s _ => stepAt_ray hG hC hT hu _ s)
    (fun s hs => sub_m_pos hb2 hs.1 hs.2) (by simp) ?_ s ⟨hs, hsb⟩
  · linarith
  · have h1 := le_treeValue hG (homBound hC hT) (b • u) zero_le_one
    rw [hG.smul b u hb.le, sqrt_one, mul_one] at h1
    rw [div_mul_cancel₀ _ hb.ne', hu]
    have h2 : b * H u - C ≤ homValue H N C (b • u) 1 := h1
    linarith

/-- **The value on a ray**, up to `b √W`. -/
theorem ray_bound {b : ℝ} (hb : 0 < b) (hb2 : b ^ 2 ≤ 2) (S : G) {W : ℝ} (hW : 0 < W) (hS : N S ≤ b * √W) :
    -homValue H N C 0 1 * pot (N S) W + (b - C - -homValue H N C 0 1 * m b) / b * N S + (H S - N S)
      ≤ homValue H N C S W := by
  have hr : 0 < √W := sqrt_pos.2 hW
  rcases (hG.N_nonneg S).eq_or_lt with h0 | h0
  · have h1 := treeValue_lip hG (homBound hC hT) 0 S hW.le
    have h2 := hG.neg_le_two S
    have h3 := hG.le_two S
    have h4 : homValue H N C 0 W ≤ homValue H N C S W + H (0 - S) := h1
    rw [zero_sub, homValue_zero hG hC hT hW] at h4
    rw [← h0] at h2 h3 ⊢
    simp only [pot, zero_div, m_zero]
    linarith
  · have hs : 0 ≤ N S / √W := by positivity
    have hsb : N S / √W ≤ b := (div_le_iff₀ hr).2 hS
    have hu : N ((N S)⁻¹ • S) = 1 := by
      rw [hG.N_smul, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
    have h1 := mul_le_mul_of_nonneg_left (ray_bound_one hG hC hT hb hb2 hu hs hsb) hr.le
    have h2 : (N S / √W) • (N S)⁻¹ • S = (√W)⁻¹ • S := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [h2, ← homValue_eq hG hC hT S hW, hu, hG.smul _ _ (inv_nonneg.2 h0.le)] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [pot]
    field_simp

/-- **Every tree**: `E H(Z) ≤ (C/γ) E N(Z)`. -/
theorem TreeBound.mean_le_div (t : FairTree G) :
    t.mean N (fun Z _ => H Z) 0 0 ≤ C / gamma * t.mean N (fun Z _ => N Z) 0 0 := by
  have hγ := gamma_pos
  have hγ2 : gamma ^ 2 ≤ 2 := by linarith [gamma_sq_lt]
  set q := -homValue H N C 0 1 with hq
  have hq0 : 0 ≤ q := by linarith [homValue_zero_nonpos hC hT]
  set T := t.mean N (fun _ τ => τ) 0 0 with hTdef
  have hT0 : 0 ≤ T := by
    rw [← t.mean_const (N := N) 0 0 0]
    exact t.mean_mono (fun _ τ hτ => hτ) 0
  set a := t.mean N (fun Z _ => H Z) 0 0 with ha
  set d := t.mean N (fun Z _ => N Z) 0 0 with hd
  set R := t.reach N with hR
  have key : ∀ W, 1 ≤ W → R ≤ gamma * √W → a - C / gamma * d ≤ q * T / (2 * √W) := fun W hW hRW => by
    have hW0 : 0 < W := by linarith
    have hr : 0 < √W := sqrt_pos.2 hW0
    have h1 := homValue_mean hG hC hT t 0 hW0.le
    rw [homValue_zero hG hC hT hW0] at h1
    have h2 : t.mean N (fun Z τ => H Z - C / gamma * N Z + -q * √τ) 0 W ≤ t.mean N (homValue H N C) 0 W := by
      refine t.mean_mono_reach hG.N_add_le (fun S y => ?_) 0 fun Z τ hτ hZ => ?_
      · rw [sub_eq_add_neg, ← hG.N_neg y]
        exact hG.N_add_le _ _
      · rw [hG.N_zero, zero_add] at hZ
        have hτ0 : 0 < τ := by linarith
        have h3 : N Z ≤ gamma * √τ :=
          (hZ.trans hRW).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hτ) hγ.le)
        refine le_trans ?_ (ray_bound hG hC hT hγ hγ2 Z hτ0 h3)
        rw [m_gamma, ← hq]
        have h4 : -√τ ≤ pot (N Z) τ := by
          have h5 := le_pot (N Z) hτ0
          have h6 : 0 ≤ N Z ^ 2 / (2 * √τ) := by positivity
          linarith
        have h5 := mul_le_mul_of_nonneg_left h4 hq0
        have h6 : (gamma - C - q * 0) / gamma * N Z = N Z - C / gamma * N Z := by field_simp; ring
        rw [h6]
        linarith
    have h3 : t.mean N (fun Z τ => H Z - C / gamma * N Z + -q * √τ) 0 W
        = a - C / gamma * d + -q * t.mean N (fun _ τ => √τ) 0 W := by
      rw [t.mean_add (fun Z _ => H Z - C / gamma * N Z) (fun _ τ => -q * √τ), t.mean_mul (-q) (fun _ τ => √τ),
        t.mean_sub_mul (C / gamma) (fun Z _ => H Z) (fun Z _ => N Z), t.mean_clock _ 0 W 0, t.mean_clock N 0 W 0]
    have h4 : t.mean N (fun _ τ => √τ) 0 W ≤ √W + 1 / (2 * √W) * T := by
      have e1 : √W + 1 / (2 * √W) * T = t.mean N (fun _ τ => √W + 1 / (2 * √W) * τ) 0 0 := by
        rw [t.mean_add (fun _ _ => √W) (fun _ τ => 1 / (2 * √W) * τ), t.mean_const, t.mean_mul _ (fun _ τ => τ)]
      rw [t.mean_zero _ 0 W, e1]
      refine t.mean_mono (fun Z τ hτ => ?_) 0
      have h5 := (sqrt_tangent hW0 hτ).1
      rw [add_comm τ W]
      refine h5.trans (le_of_eq ?_)
      ring
    have h5 := mul_le_mul_of_nonneg_left h4 hq0
    have h6 : √W * homValue H N C 0 1 = -(q * √W) := by rw [hq]; ring
    rw [h3] at h2
    rw [h6] at h1
    have h7 : q * T / (2 * √W) = q * (1 / (2 * √W) * T) := by ring
    rw [h7]
    linarith
  by_contra hlt
  push Not at hlt
  set δ := a - C / gamma * d with hδ
  have hδ0 : 0 < δ := by linarith
  have hR0 : 0 ≤ |R| / gamma := by positivity
  have hx0 : 0 ≤ q * T / δ := by positivity
  set W := (1 + |R| / gamma + q * T / δ) ^ 2 with hWdef
  have hs : √W = 1 + |R| / gamma + q * T / δ := sqrt_sq (by positivity)
  have h1 := key W (by rw [hWdef]; exact one_le_pow₀ (by linarith)) (by
    rw [hs]
    have h2 : gamma * (1 + |R| / gamma + q * T / δ) = gamma + |R| + gamma * (q * T / δ) := by field_simp
    rw [h2]
    have := mul_nonneg hγ.le hx0
    linarith [le_abs_self R])
  rw [le_div_iff₀ (by rw [hs]; positivity), hs] at h1
  have h2 : δ * (q * T / δ) = q * T := by field_simp
  have h3 := mul_nonneg hδ0.le hR0
  have h4 := mul_nonneg hδ0.le hx0
  nlinarith

end

/-! ## The defect -/

/-- The defect of the parallelogram identity for `N`. -/
noncomputable def gDefect (N : G → ℝ) : ℝ :=
  (⨆ p : G × G, (N (p.1 + p.2) ^ 2 + N (p.1 - p.2) ^ 2) / (2 * N p.1 ^ 2 + 2 * N p.2 ^ 2)) - 1

section

variable (hG : Gain H N)
include hG

theorem Gain.N_sub_le (x y : G) : N (x - y) ≤ N x + N y := by
  rw [sub_eq_add_neg, ← hG.N_neg y]
  exact hG.N_add_le _ _

theorem Gain.parallelogram_le_two (x y : G) :
    N (x + y) ^ 2 + N (x - y) ^ 2 ≤ 2 * (2 * N x ^ 2 + 2 * N y ^ 2) := by
  have h1 := pow_le_pow_left₀ (hG.N_nonneg _) (hG.N_add_le x y) 2
  have h2 := pow_le_pow_left₀ (hG.N_nonneg _) (hG.N_sub_le x y) 2
  linarith [sq_nonneg (N x - N y)]

theorem Gain.defect_bddAbove : BddAbove (Set.range fun p : G × G =>
    (N (p.1 + p.2) ^ 2 + N (p.1 - p.2) ^ 2) / (2 * N p.1 ^ 2 + 2 * N p.2 ^ 2)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact div_le_of_le_mul₀ (by positivity) zero_le_two (hG.parallelogram_le_two _ _)

theorem Gain.defect_nonneg {e : G} (he : N e = 1) : 0 ≤ gDefect N := by
  have h := le_ciSup hG.defect_bddAbove ((e, 0) : G × G)
  simp only [add_zero, sub_zero, he, hG.N_zero] at h
  norm_num at h
  rw [gDefect]
  linarith

/-- A pair of unit vectors and weights with a defect above any number below the supremum. -/
theorem Gain.exists_pair {κ₀ : ℝ} (h0 : 0 ≤ κ₀) (h : κ₀ < gDefect N) :
    ∃ (u u' : G) (p p' κ : ℝ), N u = 1 ∧ N u' = 1 ∧ 0 ≤ p ∧ 0 ≤ p' ∧ p ^ 2 + p' ^ 2 = 1 ∧
      κ₀ < κ ∧ κ ≤ 1 ∧ N (p • u + p' • u') ^ 2 + N (p • u - p' • u') ^ 2 = 2 * (1 + κ) := by
  have h1 : κ₀ + 1 < ⨆ p : G × G,
      (N (p.1 + p.2) ^ 2 + N (p.1 - p.2) ^ 2) / (2 * N p.1 ^ 2 + 2 * N p.2 ^ 2) := by
    rw [gDefect] at h
    linarith
  obtain ⟨⟨x, y⟩, hxy⟩ := exists_lt_of_lt_ciSup h1
  dsimp only at hxy
  have nx := hG.N_nonneg x
  have ny := hG.N_nonneg y
  have h2 : 1 < (N (x + y) ^ 2 + N (x - y) ^ 2) / (2 * N x ^ 2 + 2 * N y ^ 2) := by linarith
  have hden : 0 < 2 * N x ^ 2 + 2 * N y ^ 2 := by
    by_contra hcon
    have : 2 * N x ^ 2 + 2 * N y ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
    rw [this, div_zero] at h2
    linarith
  rw [lt_div_iff₀ hden, one_mul] at h2
  have b1 := pow_le_pow_left₀ (hG.N_nonneg _) (hG.N_add_le x y) 2
  have b2 := pow_le_pow_left₀ (hG.N_nonneg _) (hG.N_sub_le x y) 2
  have hx0 : 0 < N x := by
    refine lt_of_le_of_ne nx fun hx => ?_
    rw [← hx] at h2 b1 b2
    linarith
  have hy0 : 0 < N y := by
    refine lt_of_le_of_ne ny fun hy => ?_
    rw [← hy] at h2 b1 b2
    linarith
  set s := √(N x ^ 2 + N y ^ 2) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have e : s ^ 2 = N x ^ 2 + N y ^ 2 := sq_sqrt (by positivity)
  set r := (N (x + y) ^ 2 + N (x - y) ^ 2) / (2 * N x ^ 2 + 2 * N y ^ 2) with hr
  have hr2 : r ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (hG.parallelogram_le_two x y)
  have hrs : N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * r * s ^ 2 := by
    rw [hr, e]
    field_simp
  have k1 : (N x / s) • (N x)⁻¹ • x = s⁻¹ • x := by
    rw [smul_smul]
    congr 1
    field_simp
  have k2 : (N y / s) • (N y)⁻¹ • y = s⁻¹ • y := by
    rw [smul_smul]
    congr 1
    field_simp
  refine ⟨(N x)⁻¹ • x, (N y)⁻¹ • y, N x / s, N y / s, r - 1, ?_, ?_, by positivity, by positivity, ?_,
    by linarith, by linarith, ?_⟩
  · rw [hG.N_smul, abs_of_pos (inv_pos.2 hx0), inv_mul_cancel₀ hx0.ne']
  · rw [hG.N_smul, abs_of_pos (inv_pos.2 hy0), inv_mul_cancel₀ hy0.ne']
  · rw [div_pow, div_pow, ← add_div, ← e, div_self (by positivity)]
  · rw [k1, k2, ← smul_add, ← smul_sub, hG.N_smul, hG.N_smul, abs_of_pos (inv_pos.2 hs0),
      mul_pow, mul_pow, ← mul_add, hrs]
    field_simp
    ring

/-- The mean `E` of `N` at `p u ± p' u'`: `1/2 ≤ E` and `E² ≤ 1 + κ`. -/
theorem Gain.mean_norm {u u' : G} {p p' κ : ℝ} (hu : N u = 1) (hu' : N u' = 1) (hp : 0 ≤ p)
    (hp' : 0 ≤ p') (hpp : p ^ 2 + p' ^ 2 = 1)
    (hκ : N (p • u + p' • u') ^ 2 + N (p • u - p' • u') ^ 2 = 2 * (1 + κ)) :
    1 / 2 ≤ (N (p • u + p' • u') + N (p • u - p' • u')) / 2 ∧
      ((N (p • u + p' • u') + N (p • u - p' • u')) / 2) ^ 2 ≤ 1 + κ := by
  have h1 : 2 * p ≤ N (p • u + p' • u') + N (p • u - p' • u') := by
    have h2 := hG.N_add_le (p • u + p' • u') (p • u - p' • u')
    have h3 : p • u + p' • u' + (p • u - p' • u') = (2 * p) • u := by module
    rwa [h3, hG.N_smul, hu, mul_one, abs_of_nonneg (by positivity)] at h2
  have h1' : 2 * p' ≤ N (p • u + p' • u') + N (p • u - p' • u') := by
    have h2 := hG.N_sub_le (p • u + p' • u') (p • u - p' • u')
    have h3 : p • u + p' • u' - (p • u - p' • u') = (2 * p') • u' := by module
    rwa [h3, hG.N_smul, hu', mul_one, abs_of_nonneg (by positivity)] at h2
  have h4 : 1 ≤ p + p' := by
    by_contra h
    nlinarith [mul_nonneg hp hp']
  refine ⟨by linarith, ?_⟩
  linarith [sq_nonneg (N (p • u + p' • u') - N (p • u - p' • u'))]

/-- One tree of depth two at the clock `1`. -/
theorem TreeBound.pair_arith {C b p p' x κ : ℝ} (hC : 0 ≤ C) (hT : TreeBound H N C) (hb : 0 < b) (hb2 : b ^ 2 ≤ 2)
    {u u' : G} (hu : N u = 1) (hu' : N u' = 1) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hpp : p ^ 2 + p' ^ 2 = 1)
    (hκ : N (p • u + p' • u') ^ 2 + N (p • u - p' • u') ^ 2 = 2 * (1 + κ)) (hx : 0 < x) (hxb : 2 * x ≤ b) :
    ∃ q, 0 ≤ q ∧ q * (x ^ 2 / 2 * (κ - x ^ 2 * (1 + κ)))
      + (b - C - q * m b) / b * (x * ((N (p • u + p' • u') + N (p • u - p' • u')) / 2)) ≤ 0 := by
  set q := -homValue H N C 0 1 with hq
  have hq0 : 0 ≤ q := by linarith [homValue_zero_nonpos hC hT]
  refine ⟨q, hq0, ?_⟩
  set P := N (p • u + p' • u') with hP
  set Q := N (p • u - p' • u') with hQ
  set A := (b - C - q * m b) / b with hA
  have hP0 : 0 ≤ P := hG.N_nonneg _
  have hQ0 : 0 ≤ Q := hG.N_nonneg _
  have hp1 : p ≤ 1 := by nlinarith
  have hp1' : p' ≤ 1 := by nlinarith
  have n1 : N (p • u) = p := by rw [hG.N_smul, hu, mul_one, abs_of_nonneg hp]
  have n2 : N (p' • u') = p' := by rw [hG.N_smul, hu', mul_one, abs_of_nonneg hp']
  have hP2 : P ≤ 2 := by linarith [hG.N_add_le (p • u) (p' • u')]
  have hQ2 : Q ≤ 2 := by linarith [hG.N_sub_le (p • u) (p' • u')]
  have hr : 1 ≤ √(1 + x ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg x])
  -- the value at a leaf
  have corner : ∀ (R : ℝ) (S : G), R ≤ 2 → R ^ 2 ≤ 2 * (1 + κ) → N S = x * R →
      -q + q * x ^ 2 * R ^ 2 / 2 + A * x * R - q / 2 * (1 + x ^ 2 * (1 + κ)) * x ^ 2 + (H S - N S)
        ≤ homValue H N C S (1 + x ^ 2) := by
    intro R S hR2 hRκ hS
    have h1 := ray_bound hG hC hT hb hb2 S (by positivity : 0 < 1 + x ^ 2) (by
      rw [hS]
      nlinarith)
    have h2 := corner_le (A := A) (x := x) hq0 one_pos (sq_nonneg x) hRκ
    rw [sqrt_one, mul_one, mul_one, one_mul, ← hS] at h2
    rw [← hq, ← hA] at h1
    linarith
  have cP := corner P (x • (p • u + p' • u')) hP2 (by linarith [sq_nonneg Q])
    (by rw [hG.N_smul, abs_of_pos hx])
  have cP' := corner P (-(x • (p • u + p' • u'))) hP2 (by linarith [sq_nonneg Q])
    (by rw [hG.N_neg, hG.N_smul, abs_of_pos hx])
  have cQ := corner Q (x • (p • u - p' • u')) hQ2 (by linarith [sq_nonneg P])
    (by rw [hG.N_smul, abs_of_pos hx])
  have cQ' := corner Q (-(x • (p • u - p' • u'))) hQ2 (by linarith [sq_nonneg P])
    (by rw [hG.N_neg, hG.N_smul, abs_of_pos hx])
  have o1 := hG.pair (x • (p • u + p' • u'))
  have o2 := hG.pair (x • (p • u - p' • u'))
  rw [hG.N_neg] at cP' cQ'
  have key := homValue_mean hG hC hT (.node (x • p • u) (.node (x • p' • u') .leaf .leaf)
    (.node (x • p' • u') .leaf .leaf)) 0 zero_le_one
  have e1 : N (x • p • u) = x * p := by rw [hG.N_smul, n1, abs_of_pos hx]
  have e2 : N (x • p' • u') = x * p' := by rw [hG.N_smul, n2, abs_of_pos hx]
  have e3 : 1 + (x * p) ^ 2 + (x * p') ^ 2 = 1 + x ^ 2 := by
    rw [mul_pow, mul_pow, add_assoc, ← mul_add, hpp, mul_one]
  simp only [FairTree.mean_node, FairTree.mean_leaf, e1, e2, e3] at key
  rw [show (0 : G) + x • p • u + x • p' • u' = x • (p • u + p' • u') by module,
    show (0 : G) + x • p • u - x • p' • u' = x • (p • u - p' • u') by module,
    show (0 : G) - x • p • u + x • p' • u' = -(x • (p • u - p' • u')) by module,
    show (0 : G) - x • p • u - x • p' • u' = -(x • (p • u + p' • u')) by module] at key
  have hκ' : 1 + κ = (P ^ 2 + Q ^ 2) / 2 := by linarith
  have e4 : homValue H N C 0 1 = -q := by rw [hq, neg_neg]
  rw [e4] at key
  have goal : q * (x ^ 2 / 2 * (κ - x ^ 2 * (1 + κ))) + A * (x * ((P + Q) / 2))
      = (q * x ^ 2 * P ^ 2 / 2 + A * x * P + (q * x ^ 2 * Q ^ 2 / 2 + A * x * Q)) / 2
        - q / 2 * (1 + x ^ 2 * (1 + κ)) * x ^ 2 := by
    have : κ = (P ^ 2 + Q ^ 2) / 2 - 1 := by linarith
    rw [this]
    ring
  rw [goal]
  linarith

/-- Two directions with a defect `κ = t²`. -/
theorem TreeBound.le_of_pair {C : ℝ} (hC : 0 ≤ C) (hT : TreeBound H N C)
    {u u' : G} {p p' t : ℝ} (hu : N u = 1) (hu' : N u' = 1) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hpp : p ^ 2 + p' ^ 2 = 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hκ : N (p • u + p' • u') ^ 2 + N (p • u - p' • u') ^ 2 = 2 * (1 + t ^ 2)) :
    gamma + t ^ 3 / 19 ≤ C := by
  by_contra h
  push Not at h
  obtain ⟨b, hb⟩ : ∃ b, b = gamma + t ^ 3 / 19 := ⟨_, rfl⟩
  obtain ⟨hbs, hμ⟩ := m_div_le ht ht1 hb
  obtain ⟨hE1, hE2⟩ := hG.mean_norm hu hu' hp hp' hpp hκ
  have hb1 : 1 < b := by linarith [one_lt_gamma, pow_pos ht 3]
  have hb0 : 0 < b := by linarith
  have hw2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt (by positivity)
  have hw1 : 1 ≤ √(1 + t ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg t])
  have hw0 : 0 < √(1 + t ^ 2) := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = t / (2 * √(1 + t ^ 2)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxw : x * √(1 + t ^ 2) = t / 2 := by rw [hx]; field_simp
  have hx1 : x ≤ t / 2 := by rw [← hxw]; exact le_mul_of_one_le_right hx0.le hw1
  have hx2 : x ^ 2 * (1 + t ^ 2) = t ^ 2 / 4 := by
    rw [← hw2, ← mul_pow, hxw]
    ring
  have hloss := loss_le ht ht1 hw0 hw2 hxw hμ (by linarith) (le_sqrt_of_sq_le hE2)
  have ha0 : 0 < (b - C) / b := div_pos (by linarith) hb0
  obtain ⟨q, hq, hle⟩ := TreeBound.pair_arith hG hC hT hb0 hbs hu hu' hp hp' hpp hκ hx0 (by linarith)
  have h1 : (b - C - q * m b) / b = (b - C) / b - q * (m b / b) := by field_simp
  rw [h1, hx2] at hle
  have h2 := mul_nonneg (mul_nonneg hq hx0.le) (sub_nonneg.2 hloss)
  have h3 := mul_nonneg (mul_nonneg ha0.le hx0.le) (sub_nonneg.2 hE1)
  have h4 := mul_pos ha0 hx0
  linarith

/-- `C` is at least `γ`. -/
theorem TreeBound.gamma_le {C : ℝ} (hC : 0 ≤ C) (hT : TreeBound H N C) {e : G} (he : N e = 1) : gamma ≤ C := by
  have h := TreeBound.mean_le_div hG hC hT (.node e .leaf .leaf)
  simp only [FairTree.mean_node, FairTree.mean_leaf, zero_add, zero_sub, hG.pair, hG.N_neg, he] at h
  have h1 : 1 ≤ C / gamma := by linarith
  rwa [le_div_iff₀ gamma_pos, one_mul] at h1

/-- **The bound by the defect**. -/
theorem TreeBound.defect_le {C : ℝ} (hC : 0 ≤ C) (hT : TreeBound H N C) {e : G} (he : N e = 1) :
    gamma + gDefect N ^ (3 / 2 : ℝ) / 19 ≤ C := by
  by_contra h
  push Not at h
  have h1 := TreeBound.gamma_le hG hC hT he
  have h2 : 0 ≤ 19 * (C - gamma) := by linarith
  have hd := hG.defect_nonneg he
  have h3 : (19 * (C - gamma)) ^ (2 / 3 : ℝ) < gDefect N := by
    have h4 := rpow_lt_rpow h2 (by linarith : 19 * (C - gamma) < gDefect N ^ (3 / 2 : ℝ))
      (by norm_num : (0 : ℝ) < 2 / 3)
    rwa [← rpow_mul hd, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, rpow_one] at h4
  obtain ⟨u, u', p, p', κ, hu, hu', hp, hp', hpp, hκ0, hκ1, hκ⟩ := hG.exists_pair (by positivity) h3
  have hκp : 0 < κ := lt_of_le_of_lt (by positivity) hκ0
  have ht : √κ ^ 2 = κ := sq_sqrt hκp.le
  have h7 := TreeBound.le_of_pair hG hC hT (t := √κ) hu hu' hp hp' hpp (sqrt_pos.2 hκp) (sqrt_le_one.2 hκ1)
    (by rw [ht]; exact hκ)
  have h5 : κ ^ (3 / 2 : ℝ) = √κ ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hκp.le]
    norm_num
  have h6 := rpow_lt_rpow (by positivity) hκ0 (by norm_num : (0 : ℝ) < 3 / 2)
  rw [← rpow_mul h2, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, rpow_one, h5] at h6
  linarith

end

end UnknownHorizon
