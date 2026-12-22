/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Compare
public import HorizonPrices.Lp.Omega
public import HorizonPrices.Lp.TwoPoint

@[expose] public section

/-!
# The game on the norm: `ω(q - 1) ≤ C`

The proof of `omega_le_price`, through the value of the trees. In `ℓ_q` the norm `r` of the sum can move to
`|r ± a|`, or to `((|r + a|^q + |r - a|^q) / 2)^(1/q)` for both signs. `RTree` is a finite tree of such moves, `radial` the
supremum of `E [r - C √τ]` over them. If it is at most `0` at `r = 0`, then `C ≥ ω(q - 1)` (`omega_le_of_radial`): the
second move bounds it from below on `[0, y₀]`, the first one beyond, and the two bounds make a corner at `y₀`.
-/

open Real Set Filter Topology UnknownHorizon

namespace HorizonPrices

/-- A finite tree of moves of the norm. -/
inductive RTree where
  | leaf : RTree
  | line (a : ℝ) (plus minus : RTree) : RTree
  | rad (a : ℝ) (next : RTree) : RTree

namespace RTree

/-- The mean of `r - C √τ` over the leaves, from the norm `r` and the clock `W`. -/
noncomputable def mean (C q : ℝ) : RTree → ℝ → ℝ → ℝ
  | .leaf, r, W => r - C * √W
  | .line a p p', r, W => (p.mean C q |r + a| (W + a ^ 2) + p'.mean C q |r - a| (W + a ^ 2)) / 2
  | .rad a p, r, W => p.mean C q (mean2 q r a) (W + a ^ 2)

/-- All the steps multiplied by `l`. -/
def scale (l : ℝ) : RTree → RTree
  | .leaf => .leaf
  | .line a p p' => .line (l * a) (p.scale l) (p'.scale l)
  | .rad a p => .rad (l * a) (p.scale l)

variable {C q : ℝ}

theorem mean_lip (hq : 1 ≤ q) (t : RTree) (r r' W : ℝ) : t.mean C q r W ≤ t.mean C q r' W + |r - r'| := by
  induction t generalizing r r' W with
  | leaf =>
    simp only [mean]
    linarith [le_abs_self (r - r')]
  | line a p p' ih ih' =>
    have h1 := ih |r + a| |r' + a| (W + a ^ 2)
    have h2 := ih' |r - a| |r' - a| (W + a ^ 2)
    have h3 := abs_abs_sub_abs_le_abs_sub (r + a) (r' + a)
    have h4 := abs_abs_sub_abs_le_abs_sub (r - a) (r' - a)
    rw [add_sub_add_right_eq_sub] at h3
    rw [sub_sub_sub_cancel_right] at h4
    simp only [mean]
    linarith
  | rad a p ih =>
    have h1 := ih (mean2 q r a) (mean2 q r' a) (W + a ^ 2)
    have h2 := mean2_lip hq r r' a
    have h3 := mean2_lip hq r' r a
    rw [abs_sub_comm] at h3
    have h4 : |mean2 q r a - mean2 q r' a| ≤ |r - r'| := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    simp only [mean]
    linarith

theorem mean_scale (hq : 0 < q) {l : ℝ} (hl : 0 ≤ l) (t : RTree) (r W : ℝ) :
    (t.scale l).mean C q (l * r) (l ^ 2 * W) = l * t.mean C q r W := by
  induction t generalizing r W with
  | leaf =>
    simp only [mean, scale]
    rw [sqrt_mul (sq_nonneg l), sqrt_sq hl]
    ring
  | line a p p' ih ih' =>
    simp only [mean, scale]
    rw [← mul_add l r a, ← mul_sub l r a, abs_mul, abs_mul, abs_of_nonneg hl, mul_pow, ← mul_add, ih, ih']
    ring
  | rad a p ih =>
    simp only [mean, scale]
    rw [mean2_smul hq hl, mul_pow, ← mul_add, ih]

end RTree

/-- The supremum of the means over all the trees of moves. -/
noncomputable def radial (C q r W : ℝ) : ℝ := sSup {x | ∃ t : RTree, t.mean C q r W = x}

section Value

variable {C q : ℝ} (hq : 1 ≤ q) (h0 : ∀ (t : RTree) (W : ℝ), 0 ≤ W → t.mean C q 0 W ≤ 0)

theorem radial_le {r W x : ℝ} (h : ∀ t : RTree, t.mean C q r W ≤ x) : radial C q r W ≤ x := by
  refine csSup_le ⟨_, .leaf, rfl⟩ ?_
  rintro _ ⟨t, rfl⟩
  exact h t

include h0 in
theorem radial_zero {W : ℝ} (hW : 0 ≤ W) : radial C q 0 W ≤ 0 := radial_le fun t => h0 t W hW

include hq h0

theorem mean_le_radial (t : RTree) (r : ℝ) {W : ℝ} (hW : 0 ≤ W) : t.mean C q r W ≤ radial C q r W := by
  refine le_csSup ⟨|r - 0|, ?_⟩ ⟨t, rfl⟩
  rintro _ ⟨t, rfl⟩
  linarith [t.mean_lip (C := C) hq r 0 W, h0 t W hW]

theorem le_radial (r : ℝ) {W : ℝ} (hW : 0 ≤ W) : r - C * √W ≤ radial C q r W := mean_le_radial hq h0 .leaf r hW

theorem radial_lip (r r' : ℝ) {W : ℝ} (hW : 0 ≤ W) : radial C q r W ≤ radial C q r' W + |r - r'| :=
  radial_le fun t => (t.mean_lip hq r r' W).trans (add_le_add_left (mean_le_radial hq h0 t r' hW) _)

theorem radial_line (r a : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    (radial C q |r + a| (W + a ^ 2) + radial C q |r - a| (W + a ^ 2)) / 2 ≤ radial C q r W := by
  have h1 : radial C q |r + a| (W + a ^ 2) ≤ 2 * radial C q r W - radial C q |r - a| (W + a ^ 2) :=
    radial_le fun t => by
      have h2 : radial C q |r - a| (W + a ^ 2) ≤ 2 * radial C q r W - t.mean C q |r + a| (W + a ^ 2) :=
        radial_le fun t' => by
          have h3 := mean_le_radial hq h0 (.line a t t') r hW
          simp only [RTree.mean] at h3
          linarith
      linarith
  linarith

theorem radial_rad (r a : ℝ) {W : ℝ} (hW : 0 ≤ W) : radial C q (mean2 q r a) (W + a ^ 2) ≤ radial C q r W :=
  radial_le fun t => mean_le_radial hq h0 (.rad a t) r hW

theorem radial_smul_le {l : ℝ} (hl : 0 ≤ l) (r : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    l * radial C q r W ≤ radial C q (l * r) (l ^ 2 * W) := by
  rcases hl.eq_or_lt with rfl | hl0
  · have h1 := le_radial hq h0 (0 * r) (by positivity : 0 ≤ (0 : ℝ) ^ 2 * W)
    simpa using h1
  · have h1 : radial C q r W ≤ radial C q (l * r) (l ^ 2 * W) / l := radial_le fun t => by
      rw [le_div_iff₀ hl0, mul_comm, ← t.mean_scale (by linarith) hl]
      exact mean_le_radial hq h0 _ _ (by positivity)
    rwa [le_div_iff₀ hl0, mul_comm] at h1

/-- The value at the clock `ρ²`, from the clock `1`. -/
theorem mul_radial_le {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : ρ * radial C q (x / ρ) 1 ≤ radial C q x (ρ ^ 2) := by
  have h1 := radial_smul_le hq h0 hρ.le (x / ρ) zero_le_one
  rwa [mul_div_cancel₀ _ hρ.ne', mul_one] at h1

theorem continuous_radial : Continuous fun y => radial C q y 1 := by
  refine (LipschitzWith.of_le_add fun y y' => ?_ : LipschitzWith 1 fun y => radial C q y 1).continuous
  rw [Real.dist_eq]
  exact radial_lip hq h0 y y' zero_le_one

theorem stepAt_radial {s : ℝ} (hs : 0 < s) : StepAt (fun y => radial C q y 1) s := by
  filter_upwards [Ioo_mem_nhdsGT hs] with t ht
  have hρ : 0 < √(1 + t ^ 2) := by positivity
  have e : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt (by positivity)
  have h1 := radial_line hq h0 s t zero_le_one
  rw [abs_of_pos (by linarith [ht.1] : 0 < s + t), abs_of_pos (by linarith [ht.2] : 0 < s - t)] at h1
  have h2 := mul_radial_le hq h0 hρ (s + t)
  have h3 := mul_radial_le hq h0 hρ (s - t)
  rw [e] at h2 h3
  linarith

end Value

/-! ## The second move, on `[0, y₀]` -/

section Rad

variable {C q : ℝ} (hq : 2 < q) (h0 : ∀ (t : RTree) (W : ℝ), 0 ≤ W → t.mean C q 0 W ≤ 0)

/-- What one small move of the second kind does: the point reached, and the clock. -/
theorem rad_limits (hq : 2 < q) {x : ℝ} (hx : 0 < x) (hxq : x ^ 2 < q - 1) :
    Tendsto (fun a => mean2 q x a / √(1 + a ^ 2)) (𝓝[>] 0) (𝓝[>] x) ∧
    Tendsto (fun a => a ^ 2 / (mean2 q x a / √(1 + a ^ 2) - x)) (𝓝[>] 0) (𝓝 (2 * x / (q - 1 - x ^ 2))) ∧
    Tendsto (fun a => ((q - 1) * (1 + a ^ 2) - mean2 q x a ^ 2 - (q - 1 - x ^ 2)) / a ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < q - 1 - x ^ 2 := by linarith
  have hlim := tendsto_mean2_sq (by linarith : 1 < q) hx
  have hsq : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_pow two_ne_zero] at h2
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  -- the third limit
  have h3 : Tendsto (fun a => ((q - 1) * (1 + a ^ 2) - mean2 q x a ^ 2 - (q - 1 - x ^ 2)) / a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := q - 1)).sub hlim
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hpos] with a ha
    have := ha.ne'
    field_simp
    ring
  -- the square of the point reached
  have h4 : Tendsto (fun a => ((mean2 q x a / √(1 + a ^ 2)) ^ 2 - x ^ 2) / a ^ 2) (𝓝[>] 0) (𝓝 (q - 1 - x ^ 2)) := by
    have h1 := (hlim.sub_const (x ^ 2)).div (hsq.const_add 1) (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hpos] with a ha
    have := ha.ne'
    have h2 : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
    rw [Pi.div_apply, div_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  have h5 : Tendsto (fun a => (mean2 q x a / √(1 + a ^ 2)) ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2)) := by
    have h1 := (h4.mul hsq).add_const (x ^ 2)
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hpos] with a ha
    have := ha.ne'
    field_simp
    ring
  have hnn : ∀ a, 0 ≤ mean2 q x a / √(1 + a ^ 2) := fun a => div_nonneg (mean2_nonneg _ _ _) (sqrt_nonneg _)
  have h6 : Tendsto (fun a => mean2 q x a / √(1 + a ^ 2)) (𝓝[>] 0) (𝓝 x) := by
    have h1 := (continuous_sqrt.tendsto (x ^ 2)).comp h5
    rw [sqrt_sq hx.le] at h1
    exact h1.congr fun a => sqrt_sq (hnn a)
  have h7 : ∀ᶠ a in 𝓝[>] (0 : ℝ), x < mean2 q x a / √(1 + a ^ 2) := by
    filter_upwards [h4.eventually (lt_mem_nhds hc), hpos] with a h8 ha
    have h9 := (div_pos_iff_of_pos_right (by positivity : 0 < a ^ 2)).1 h8
    exact lt_of_pow_lt_pow_left₀ 2 (hnn a) (by linarith)
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨h6, h7⟩, ?_, h3⟩
  have h8 := (h6.add_const x).div h4 hc.ne'
  rw [← two_mul] at h8
  refine h8.congr' ?_
  filter_upwards [h7, hpos] with a h9 ha
  have h10 : mean2 q x a / √(1 + a ^ 2) - x ≠ 0 := (sub_pos.2 h9).ne'
  have h11 : mean2 q x a / √(1 + a ^ 2) + x ≠ 0 := (add_pos (hx.trans h9) hx).ne'
  have h12 := ha.ne'
  rw [Pi.div_apply, sq_sub_sq]
  generalize mean2 q x a / √(1 + a ^ 2) = z at h10 h11 ⊢
  field_simp

include hq h0

/-- One small move of the second kind, for `φ(y) / √(D - y²)`. -/
theorem rad_slope {x : ℝ} (hx : 0 < x) (hxq : x ^ 2 < q - 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ z in 𝓝[>] x, _root_.slope (fun y => radial C q y 1 / √(q - 1 - y ^ 2)) x z < ε := by
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨h1, h2, h3⟩ := rad_limits hq hx hxq
  have hc : 0 < q - 1 - x ^ 2 := by linarith
  set c := q - 1 - x ^ 2 with hcdef
  set X : ℝ → ℝ := fun a => (q - 1) * (1 + a ^ 2) - mean2 q x a ^ 2 with hX
  have hsq : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_pow two_ne_zero] at h2
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hXc : Tendsto X (𝓝[>] 0) (𝓝 c) := by
    have h4 := (h3.mul hsq).add_const c
    rw [mul_zero, zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [hpos] with a ha
    have := ha.ne'
    simp only [hX]
    field_simp
    ring
  -- the bound of the slope
  set K : ℝ → ℝ := fun a => radial C q x 1 * (-((X a - c) / a ^ 2) / (√(X a) * √c * (√(X a) + √c)))
    * (a ^ 2 / (mean2 q x a / √(1 + a ^ 2) - x)) with hK
  have hsX : Tendsto (fun a => √(X a)) (𝓝[>] 0) (𝓝 √c) := (continuous_sqrt.tendsto c).comp hXc
  have hsc : 0 < √c := sqrt_pos.2 hc
  have hK0 : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    have h4 := ((h3.neg.div ((hsX.mul_const √c).mul (hsX.add_const √c)) (by positivity)).const_mul
      (radial C q x 1)).mul h2
    rw [neg_zero, zero_div, mul_zero, zero_mul] at h4
    exact h4
  refine h1.frequently (Eventually.frequently ?_)
  have h1' := tendsto_nhdsWithin_iff.1 h1
  filter_upwards [hK0.eventually (gt_mem_nhds hε), h1'.2, hpos, hXc.eventually (lt_mem_nhds hc)] with a h4 h5 ha h6
  refine lt_of_le_of_lt ?_ h4
  have h5 : x < mean2 q x a / √(1 + a ^ 2) := h5
  set ρ := √(1 + a ^ 2) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ^ 2 = 1 + a ^ 2 := sq_sqrt (by positivity)
  set z := mean2 q x a / ρ with hz
  have h7 : ρ * radial C q z 1 ≤ radial C q x 1 := by
    have h8 := mul_radial_le hq1 h0 hρ (mean2 q x a)
    rw [hρ2] at h8
    exact h8.trans (radial_rad hq1 h0 x a zero_le_one)
  have hs : 0 < √(X a) := sqrt_pos.2 h6
  have h8 : √(q - 1 - z ^ 2) = √(X a) / ρ := by
    have e : q - 1 - z ^ 2 = X a / ρ ^ 2 := by
      rw [hz, div_pow, hρ2]
      simp only [hX]
      field_simp
    rw [e, sqrt_div h6.le, sqrt_sq hρ.le]
  have h9 : radial C q z 1 / √(q - 1 - z ^ 2) ≤ radial C q x 1 / √(X a) := by
    rw [h8, div_div_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right h7 hs.le
  have h10 : 0 < z - x := sub_pos.2 h5
  rw [slope_def_field, div_le_iff₀ h10]
  have h11 : K a * (z - x) = radial C q x 1 / √(X a) - radial C q x 1 / √c := by
    have e1 : √(X a) ^ 2 = X a := sq_sqrt h6.le
    have e2 : √c ^ 2 = c := sq_sqrt hc.le
    have e3 : X a - c = (√(X a) - √c) * (√(X a) + √c) := by
      linear_combination -e1 + e2
    have h12 : √(X a) + √c ≠ 0 := by positivity
    have h13 := ha.ne'
    have h14 := h10.ne'
    simp only [hK]
    have h15 : mean2 q x a / √(1 + a ^ 2) - x = z - x := rfl
    rw [e3, h15]
    generalize z - x = w at h14 ⊢
    field_simp
    ring
  rw [h11]
  linarith

/-- The value on `[0, y₀]`, from the second move alone. -/
theorem rad_bound {y : ℝ} (hy : 0 ≤ y) (hy0 : y ≤ √(q - 1 - 1)) :
    √(q - 1 - y ^ 2) * radial C q √(q - 1 - 1) 1 ≤ radial C q y 1 := by
  have hq1 : 1 ≤ q := by linarith
  set y₀ := √(q - 1 - 1) with hy₀
  have hs : y₀ ^ 2 = q - 1 - 1 := sq_sqrt (by linarith)
  have hy₀0 : 0 < y₀ := sqrt_pos.2 (by linarith)
  have hcont := continuous_radial (C := C) hq1 h0
  -- away from `0`
  have key : ∀ y ∈ Ioc 0 y₀, √(q - 1 - y ^ 2) * radial C q y₀ 1 ≤ radial C q y 1 := fun y hy => by
    have hpos : ∀ x ∈ Icc y y₀, 0 < q - 1 - x ^ 2 := fun x hx => by
      have := pow_le_pow_left₀ (hy.1.le.trans hx.1) hx.2 2
      linarith
    have h1 := image_le_of_liminf_slope_right_le_deriv_boundary
      (f := fun y => radial C q y 1 / √(q - 1 - y ^ 2)) (a := y) (b := y₀)
      (B := fun _ => radial C q y 1 / √(q - 1 - y ^ 2)) (B' := fun _ => 0)
      (hcont.continuousOn.div ((continuous_const.sub (continuous_pow 2)).sqrt).continuousOn
        fun x hx => (sqrt_pos.2 (hpos x hx)).ne')
      le_rfl continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
      (fun x hx ε hε => rad_slope hq h0 (hy.1.trans_le hx.1)
        (by linarith [hpos x (Ico_subset_Icc_self hx)]) hε) ⟨hy.2, le_rfl⟩
    rw [hs, sub_sub_cancel, sqrt_one, div_one, le_div_iff₀ (sqrt_pos.2 (hpos y ⟨le_rfl, hy.2⟩))] at h1
    linarith
  rcases hy.eq_or_lt with rfl | hy1
  · refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun y => √(q - 1 - y ^ 2) * radial C q y₀ 1) (g := fun y => radial C q y 1) ?_ ?_ ?_
    · exact (((continuous_const.sub (continuous_pow 2)).sqrt.mul continuous_const).tendsto 0).mono_left
        nhdsWithin_le_nhds
    · exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT hy₀0] with y hy
      exact key y hy
  · exact key y ⟨hy1, hy0⟩

end Rad

/-! ## The corner -/

/-- **`C ≥ ω(q - 1)`** if `C` bounds the trees of moves of the norm. -/
theorem omega_le_of_radial {C q : ℝ} (hq : 2 < q)
    (h0 : ∀ (t : RTree) (W : ℝ), 0 ≤ W → t.mean C q 0 W ≤ 0) : omega (q - 1) ≤ C := by
  have hq1 : 1 ≤ q := by linarith
  have hD : 1 ≤ q - 1 := by linarith
  by_contra hlt
  rw [not_le] at hlt
  set D := q - 1 with hDdef
  set y₀ := √(D - 1) with hy₀
  have hs : y₀ ^ 2 = D - 1 := y₀_sq hD
  have hy₀0 : 0 < y₀ := sqrt_pos.2 (by linarith)
  set f : ℝ → ℝ := fun y => radial C q y 1 with hf
  have hcont : Continuous f := continuous_radial hq1 h0
  obtain ⟨b, hb, hbω⟩ := exists_between (max_lt hlt (omega_mem hD).1)
  have hCb : C < b := (le_max_left _ _).trans_lt hb
  have hyb : y₀ < b := (le_max_right _ _).trans_lt hb
  have hb0 : 0 < b := hy₀0.trans hyb
  -- the value at `y₀`
  set q₀ := -f y₀ with hq₀
  have hq₀0 : 0 ≤ q₀ := by
    have h1 := rad_bound (C := C) hq h0 le_rfl (sqrt_nonneg _)
    have h2 := radial_zero (C := C) (q := q) h0 zero_le_one
    have h3 : 0 < √(q - 1 - 0 ^ 2) := sqrt_pos.2 (by norm_num; linarith)
    by_contra h4
    have h5 : 0 < f y₀ := by linarith
    linarith [mul_pos h3 h5]
  -- beyond `y₀`
  set ε := (b - C) / b with hε
  have hε0 : 0 < ε := div_pos (by linarith) hb0
  set g : ℝ → ℝ := fun y => q₀ * psi D y + ε * (y + y₀ * psi D y) with hg
  have hge : ∀ y, g y = (q₀ + ε * y₀) * psiA D * m y + ((q₀ + ε * y₀) * psiB D + ε) * y := fun y => by
    simp only [hg, psi]
    ring
  have hg0 : g y₀ = -q₀ := by
    simp only [hg]
    rw [hy₀, psi_y₀ hD]
    ring
  have hright : ∀ y ∈ Icc y₀ b, g y ≤ f y := fun y hy => by
    rw [hge]
    refine le_of_step (a' := -psiA D) (b' := -psiB D) hcont.continuousOn
      (fun s hs => stepAt_radial hq1 h0 (hy₀0.trans hs.1)) (fun s hs => ?_) ?_ ?_ y hy
    · have h1 := (psi_neg_iff hD hs.1).2 (hs.2.trans_lt hbω)
      rw [psi] at h1
      linarith
    · rw [← hge, hg0, hq₀, neg_neg]
    · rw [← hge]
      have h1 := (psi_neg_iff hD hyb.le).2 hbω
      have h2 := le_radial (C := C) hq1 h0 b zero_le_one
      rw [sqrt_one, mul_one] at h2
      have h3 : q₀ * psi D b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq₀0 h1.le
      have h4 : ε * (y₀ * psi D b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hε0.le (mul_nonpos_of_nonneg_of_nonpos hy₀0.le h1.le)
      have h5 : ε * b = b - C := div_mul_cancel₀ _ hb0.ne'
      have h6 : f b = radial C q b 1 := rfl
      simp only [hg]
      linarith
  have hleft : ∀ y ∈ Icc 0 y₀, -(q₀ * √(D - y ^ 2)) ≤ f y := fun y hy => by
    have h1 := rad_bound (C := C) hq h0 hy.1 hy.2
    have h2 : √(q - 1 - y ^ 2) * radial C q √(q - 1 - 1) 1 = -(q₀ * √(D - y ^ 2)) := by
      rw [hq₀]
      simp only [hf]
      ring
    rw [h2] at h1
    exact h1
  -- one small step at the corner
  set ρ : ℝ → ℝ := fun t => √(1 + t ^ 2) with hρ
  set Φ : ℝ → ℝ := fun t => (ρ t * g ((y₀ + 1 * t) / ρ t) + ρ t * -(q₀ * √(D - ((y₀ + -1 * t) / ρ t) ^ 2))) / 2 with hΦ
  have e0 : ∀ σ : ℝ, (y₀ + σ * 0) / √(1 + (0 : ℝ) ^ 2) = y₀ := fun σ => by simp
  have hΦ0 : Φ 0 = -q₀ := by
    simp only [hΦ, hρ]
    rw [e0, e0, hg0, hs, sub_sub_cancel]
    simp
  have hdg : HasDerivAt g (q₀ * dpsi D y₀ + ε * (1 + y₀ * dpsi D y₀)) y₀ :=
    ((hasDerivAt_psi D y₀).const_mul q₀).fun_add
      (((hasDerivAt_id y₀).fun_add ((hasDerivAt_psi D y₀).const_mul y₀)).const_mul ε)
  have hdΦ : HasDerivAt Φ (ε * (1 + y₀ ^ 2) / 2) 0 := by
    have r0 := hasDerivAt_root 0
    have d1 := (hdg.congr_deriv rfl).comp_of_eq (0 : ℝ) (hasDerivAt_ratio y₀ 1 0) (e0 1).symm
    have d2 := ((hasDerivAt_ratio y₀ (-1) 0).fun_pow 2).const_sub D
    have h1 : D - ((y₀ + -1 * 0) / √(1 + (0 : ℝ) ^ 2)) ^ 2 = 1 := by rw [e0, hs, sub_sub_cancel]
    have d3 := (d2.sqrt (by rw [h1]; exact one_ne_zero)).const_mul q₀
    refine (((r0.fun_mul d1).fun_add (r0.fun_mul d3.fun_neg)).div_const 2).congr_deriv ?_
    simp only [Function.comp, e0, (by rw [hs, sub_sub_cancel] : D - y₀ ^ 2 = 1)]
    rw [hy₀, dpsi_y₀, ← hy₀]
    simp
    left
    ring
  have hup : ∀ᶠ t in 𝓝[>] (0 : ℝ), -q₀ < Φ t := by
    have hd0 : 0 < ε * (1 + y₀ ^ 2) / 2 := by positivity
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hdΦ).mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
    filter_upwards [h1.eventually (lt_mem_nhds hd0), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [slope_def_field, hΦ0, sub_zero] at ht
    linarith [(div_pos_iff_of_pos_right ht0).1 ht]
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), (y₀ + 1 * t) / √(1 + t ^ 2) ∈ Ioo 0 b := eventually_ratio_mem ⟨hy₀0, hyb⟩ 1
  obtain ⟨t, h1, h2, h3, h4⟩ := ((stepAt_radial (C := C) hq1 h0 hy₀0).and (hup.and (hin.and
    (Ioo_mem_nhdsGT (lt_min hy₀0 (by positivity : 0 < 2 / y₀)))))).exists
  have ht0 : 0 < t := h4.1
  have ht1 : t < y₀ := h4.2.trans_le (min_le_left _ _)
  have ht2 : t * y₀ < 2 := (lt_div_iff₀ hy₀0).1 (h4.2.trans_le (min_le_right _ _))
  have hρt : 0 < √(1 + t ^ 2) := by positivity
  have hρ1 : 1 ≤ √(1 + t ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg t])
  have h5 : (y₀ + 1 * t) / √(1 + t ^ 2) ∈ Icc y₀ b := by
    refine ⟨?_, h3.2.le⟩
    rw [le_div_iff₀ hρt]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
    rw [mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
    have h6 : t * y₀ * (t * y₀) ≤ 2 * (t * y₀) := mul_le_mul_of_nonneg_right ht2.le (by positivity)
    linarith [sq_nonneg t]
  have h6 : (y₀ + -1 * t) / √(1 + t ^ 2) ∈ Icc 0 y₀ := by
    refine ⟨div_nonneg (by linarith) hρt.le, ?_⟩
    rw [div_le_iff₀ hρt]
    linarith [mul_le_mul_of_nonneg_left hρ1 hy₀0.le]
  have h7 := mul_le_mul_of_nonneg_left (hright _ h5) hρt.le
  have h8 := mul_le_mul_of_nonneg_left (hleft _ h6) hρt.le
  simp only [hΦ, hρ] at h2
  rw [one_mul] at h2 h7
  rw [neg_one_mul, ← sub_eq_add_neg] at h2 h8
  have h9 : f y₀ = -q₀ := by rw [hq₀, neg_neg]
  have h10 : (√(1 + t ^ 2) * f ((y₀ + t) / √(1 + t ^ 2)) + √(1 + t ^ 2) * f ((y₀ - t) / √(1 + t ^ 2))) / 2 ≤ f y₀ := h1
  linarith

end HorizonPrices
