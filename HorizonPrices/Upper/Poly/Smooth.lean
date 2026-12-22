/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Poly.Cutoff
public import HorizonPrices.Upper.Poly.Kernel
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

/-!
# A polynomial with the inequalities of a potential, up to a small error

The mean by the kernel keeps the inequalities in finite differences, up to `∫ |z|`, which is small. On a polynomial they become
inequalities on its derivatives (`exists_smooth`).
-/

open Finset Filter Metric
open scoped Topology

namespace HorizonPrices

variable {k : ℕ}

/-! ## From differences to derivatives -/

/-- The second derivative at `0` from the second difference. -/
theorem second_le {γ γ₁ : ℝ → ℝ} {γ₂ ω δ : ℝ} (h1 : ∀ s, HasDerivAt γ (γ₁ s) s) (h2 : HasDerivAt γ₁ γ₂ 0) (hδ : 0 < δ)
    (h : ∀ s ∈ Set.Ioc 0 δ, (γ s + γ (-s)) / 2 ≤ γ 0 + ω * s ^ 2) : γ₂ ≤ 2 * ω := by
  by_contra hlt
  rw [not_le] at hlt
  have n1 : ∀ s : ℝ, HasDerivAt (fun s => -s) (-1) s := fun s => hasDerivAt_neg s
  have d1 : ∀ s, HasDerivAt (fun s => γ s + γ (-s) - 2 * ω * s ^ 2) (γ₁ s - γ₁ (-s) - 4 * ω * s) s := fun s => by
    refine (((h1 s).fun_add ((h1 (-s)).comp s (n1 s))).fun_sub ((hasDerivAt_pow 2 s).const_mul (2 * ω))).congr_deriv ?_
    push_cast
    ring
  have h2' : HasDerivAt γ₁ γ₂ (-(0 : ℝ)) := by rwa [neg_zero]
  have d2 : HasDerivAt (fun s => γ₁ s - γ₁ (-s) - 4 * ω * s) (2 * γ₂ - 4 * ω) 0 := by
    refine ((h2.fun_sub (h2'.comp 0 (n1 0))).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul (4 * ω))).congr_deriv ?_
    ring
  -- the first derivative is positive on the right of `0`
  have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 d2).eventually_const_lt (by linarith : (0 : ℝ) < 2 * γ₂ - 4 * ω)
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < γ₁ t - γ₁ (-t) - 4 * ω * t := by
    filter_upwards [h3.filter_mono (nhdsWithin_mono _ fun t (ht : (0 : ℝ) < t) => ne_of_gt ht), self_mem_nhdsWithin]
      with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    simp only [zero_add, neg_zero, sub_self, mul_zero, sub_zero, smul_eq_mul] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.2 ht0')).1 ht
  obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h4
  have hu0 : (0 : ℝ) < u := hu
  set v := min u δ with hv
  have hv0 : 0 < v := lt_min hu0 hδ
  have mono : StrictMonoOn (fun s => γ s + γ (-s) - 2 * ω * s ^ 2) (Set.Icc 0 v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 v)
      (continuous_iff_continuousAt.2 fun s => (d1 s).continuousAt).continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(d1 s).deriv]
    exact hu' ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩
  have h5 := mono ⟨le_rfl, hv0.le⟩ ⟨hv0.le, le_rfl⟩ hv0
  have h6 := h v ⟨hv0, min_le_right _ _⟩
  simp only [neg_zero] at h5
  norm_num at h5
  linarith

theorem contDiff_eval (p : MvPolynomial (Fin k) ℝ) : ContDiff ℝ 2 fun t : Fin k → ℝ => MvPolynomial.eval t p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℝ i)

/-! ## The mean of a function -/

/-- `z ↦ F(t - z)`. -/
def shiftC (F : C(Fin k → ℝ, ℝ)) (t : Fin k → ℝ) : C(Fin k → ℝ, ℝ) :=
  ⟨fun z => F (t - z), F.continuous.comp (continuous_const.sub continuous_id)⟩

/-- `z ↦ |z|`. -/
def normC (k : ℕ) : C(Fin k → ℝ, ℝ) := ⟨fun z => ‖z‖, continuous_norm⟩

theorem mean_mono {A : C(Fin k → ℝ, ℝ) →ₗ[ℝ] ℝ} (hA : ∀ g : C(Fin k → ℝ, ℝ), (∀ z, 0 ≤ g z) → 0 ≤ A g)
    {g g' : C(Fin k → ℝ, ℝ)} (h : ∀ z, g z ≤ g' z) : A g ≤ A g' := by
  have h1 := hA (g' - g) fun z => sub_nonneg.2 (h z)
  rw [map_sub] at h1
  linarith

/-- `Q(e_i)`, with `Q(y) = y - y_0 (1, ..., 1)`. -/
noncomputable def unitQ [NeZero k] (i : Fin k) : Fin k → ℝ := fun l => (Pi.single i 1 : Fin k → ℝ) l - (Pi.single i 1 : Fin k → ℝ) 0

theorem norm_unitQ_le [NeZero k] (i : Fin k) : ‖unitQ i‖ ≤ 1 := by
  have h : ∀ l : Fin k, 0 ≤ (Pi.single i 1 : Fin k → ℝ) l ∧ (Pi.single i 1 : Fin k → ℝ) l ≤ 1 := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · rw [Pi.single_eq_same]; norm_num
    · rw [Pi.single_eq_of_ne hl]; norm_num
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
  rw [Real.norm_eq_abs, unitQ, abs_le]
  constructor <;> linarith [(h l).1, (h l).2, (h 0).1, (h 0).2]

/-- **The polynomial.** `f₀` satisfies in finite differences the inequalities of a potential, with the constant `P₀`. A
polynomial satisfies them on a ball with derivatives, up to `η`. -/
theorem exists_smooth [NeZero k] {f₀ : (Fin k → ℝ) → ℝ} {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hinv : ∀ y c, f₀ (fun i => y i + c) = f₀ y) (hlow : ∀ y i, (∑ j, y j) / k - y i - P₀ ≤ f₀ y)
    (hlip : ∀ y y', f₀ y ≤ f₀ y' + 2 * ‖y - y'‖)
    (htwo : ∀ y a, (∀ i j, a i - a j ≤ 1) → ∀ h, twoPt f₀ y a h ≤ f₀ y)
    (hslope : ∀ y i j R s, 0 < R → R ≤ y i - y j → 0 ≤ s → s ≤ R → f₀ (y - s • Pi.single i 1) ≤ f₀ y + s * (P₀ / R - 1 / k))
    {R η : ℝ} (hR : 3 ≤ R) (hη : 0 < η) :
    ∃ q : MvPolynomial (Fin k) ℝ, ∀ t : Fin k → ℝ, ‖t‖ ≤ R →
      (∀ a : Fin k → ℝ, ‖a‖ ≤ 1 → (∀ i j, a i - a j ≤ 1) →
        fderiv ℝ (fderiv ℝ fun t : Fin k → ℝ => MvPolynomial.eval t q) t a a
          ≤ euler (fun t : Fin k → ℝ => MvPolynomial.eval t q) t + η) ∧
      f₀ t - η ≤ MvPolynomial.eval t q ∧
      ∀ i j, t i - t j = R →
        1 / k - P₀ / (R - 2) - η ≤ fderiv ℝ (fun t : Fin k → ℝ => MvPolynomial.eval t q) t (unitQ i) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  set m₀ := P₀ + 1 with hm₀
  -- the function made positive
  set g : (Fin k → ℝ) → ℝ := fun t => f₀ t + m₀ with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    obtain ⟨i, hi⟩ := Finite.exists_min t
    have h1 := hlow t i
    have h2 : t i ≤ (∑ j, t j) / k := by
      rw [le_div_iff₀ (by linarith)]
      refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => hi j)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    simp only [hg]
    linarith
  set D : Set (Fin k → ℝ) := {a | ‖a‖ ≤ 1 ∧ ∀ i j, a i - a j ≤ 1} with hD
  have hr : ∀ h : ℝ, √(1 + h ^ 2) ≤ 1 + h ^ 2 / 2 := fun h =>
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (h ^ 2)]⟩
  have hg2 : ∀ t, ∀ a ∈ D, ∀ h, twoPt g t a h ≤ g t + m₀ / 2 * h ^ 2 := fun t a ha h => by
    have h1 := htwo t a ha.2 h
    have h2 : twoPt g t a h = twoPt f₀ t a h + √(1 + h ^ 2) * m₀ := by
      rw [twoPt, twoPt]
      ring
    have h3 := mul_le_mul_of_nonneg_right (hr h) (by linarith : 0 ≤ m₀)
    rw [h2]
    simp only [hg]
    linarith
  obtain ⟨F, ρ₂, Λ, M, hΛ, hM, F1, F2, F3, F4, F5⟩ := exists_cutoff hg0 zero_le_two
    (fun t t' => by simp only [hg]; linarith [hlip t t']) (by linarith : 0 ≤ m₀ / 2) (D := D) (fun a ha => ha.1) hg2
    (by linarith : 0 < R + 2)
  -- the mean
  set ε := η / (2 * (M + Λ) + 2) with hε
  have hc0 : 0 < 2 * (M + Λ) + 2 := by linarith
  have hε0 : 0 < ε := div_pos hη hc0
  have hεη : ε * (2 * (M + Λ) + 2) = η := div_mul_cancel₀ _ hc0.ne'
  obtain ⟨p, A, hA, A1, Aε, hp⟩ := exists_average F F2 (R + 2) hε0
  have hmono : ∀ {g g' : C(Fin k → ℝ, ℝ)}, (∀ z, g z ≤ g' z) → A g ≤ A g' := fun h => mean_mono hA h
  set P : (Fin k → ℝ) → ℝ := fun t => MvPolynomial.eval t p with hP
  have cP : ContDiff ℝ 2 P := contDiff_eval p
  have hp' : ∀ t : Fin k → ℝ, ‖t‖ ≤ R + 2 → P t = A (shiftC F t) := hp
  have Aε' : A (normC k) ≤ ε := Aε
  have Am : 0 ≤ A (normC k) := hA _ fun z => norm_nonneg z
  have hMΛ := mul_le_mul_of_nonneg_left Aε' (by linarith : 0 ≤ 2 * (M + Λ))
  have hΛε := mul_le_mul_of_nonneg_left Aε' (by linarith : 0 ≤ Λ + 1)
  have hMε := mul_nonneg hM hε0.le
  have hΛε' := mul_nonneg hΛ hε0.le
  refine ⟨p - MvPolynomial.C m₀, fun t ht => ?_⟩
  have eq1 : (fun t : Fin k → ℝ => MvPolynomial.eval t (p - MvPolynomial.C m₀)) = fun t => P t - m₀ := funext fun t => by
    simp only [map_sub, MvPolynomial.eval_C, hP]
  have eq2 : fderiv ℝ (fun t => P t - m₀) = fderiv ℝ P := funext fun t => fderiv_sub_const m₀
  have hPt : P t = A (shiftC F t) := hp' t (by linarith)
  rw [eq1, eq2, euler, eq2]
  refine ⟨fun a ha1 ha2 => ?_, ?_, fun i j hij => ?_⟩
  · -- the second derivative
    have haD : a ∈ D := ⟨ha1, ha2⟩
    set ω := m₀ / 2 + (M + Λ) * A (normC k) with hω
    have key : ∀ h ∈ Set.Ioc (0 : ℝ) 1, twoPt P t a h ≤ P t + ω * h ^ 2 := fun h hh => by
      have hh1 : |h| ≤ 1 := abs_le.2 ⟨by linarith [hh.1], hh.2⟩
      set r := √(1 + h ^ 2) with hrdef
      have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith [sq_nonneg h])
      have hr0 : 0 < r := by linarith
      have hri : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      have hri0 : 0 ≤ r⁻¹ := (inv_pos.2 hr0).le
      have near : ∀ v : Fin k → ℝ, ‖v‖ ≤ 1 → ‖r⁻¹ • (t + v)‖ ≤ R + 2 := fun v hv => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hri0]
        exact (mul_le_of_le_one_left (norm_nonneg _) hri).trans ((norm_add_le _ _).trans (by linarith))
      have hha : ‖h • a‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg a) hh1).trans ha1
      have n1 := hp' _ (near (h • a) hha)
      have n2 := hp' _ (near (-(h • a)) (by rwa [norm_neg]))
      rw [← sub_eq_add_neg] at n2
      -- the inequality at each `z`
      have pt : ∀ z, ((r / 2) • shiftC F (r⁻¹ • (t + h • a)) + (r / 2) • shiftC F (r⁻¹ • (t - h • a))) z
          ≤ (shiftC F t + (m₀ / 2 * h ^ 2) • (1 : C(Fin k → ℝ, ℝ)) + ((M + Λ) * h ^ 2) • normC k) z := fun z => by
        change r / 2 * F (r⁻¹ • (t + h • a) - z) + r / 2 * F (r⁻¹ • (t - h • a) - z)
          ≤ F (t - z) + m₀ / 2 * h ^ 2 * 1 + (M + Λ) * h ^ 2 * ‖z‖
        have move : ∀ v : Fin k → ℝ, r * F (r⁻¹ • (t + v) - z) ≤ r * F (r⁻¹ • (t - z + v)) + Λ * (h ^ 2 / 2) * ‖z‖ := fun v => by
          have e1 : r⁻¹ • (t + v) - z - r⁻¹ • (t - z + v) = -((1 - r⁻¹) • z) := by module
          have e2 : ‖r⁻¹ • (t + v) - z - r⁻¹ • (t - z + v)‖ = (1 - r⁻¹) * ‖z‖ := by
            rw [e1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          have h1 := mul_le_mul_of_nonneg_left (F3 (r⁻¹ • (t + v) - z) (r⁻¹ • (t - z + v))) hr0.le
          rw [e2] at h1
          have h2 : r * (Λ * ((1 - r⁻¹) * ‖z‖)) = Λ * ‖z‖ * (r - 1) := by
            field_simp
          have h3 := mul_le_mul_of_nonneg_left (by linarith [hr h] : r - 1 ≤ h ^ 2 / 2) (mul_nonneg hΛ (norm_nonneg z))
          linarith
        have t1 := move (h • a)
        have t2 := move (-(h • a))
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at t2
        have t3 : twoPt F (t - z) a h ≤ F (t - z) + m₀ / 2 * h ^ 2 + M * h ^ 2 * ‖z‖ := by
          have h0 : 0 ≤ M * h ^ 2 := mul_nonneg hM (sq_nonneg h)
          rcases le_or_gt ‖t - z‖ (R + 2) with h1 | h1
          · linarith [F4 (t - z) h1 a haD h, mul_nonneg h0 (norm_nonneg z)]
          · have h2 : 1 ≤ ‖z‖ := by linarith [norm_sub_le t z]
            linarith [F5 (t - z) a haD h hh1, mul_le_mul_of_nonneg_left h2 h0]
        rw [twoPt, ← hrdef] at t3
        linarith [mul_nonneg (mul_nonneg hΛ (sq_nonneg h)) (norm_nonneg z)]
      have h1 := hmono pt
      simp only [map_add, map_smul, smul_eq_mul, A1, ← n1, ← n2, ← hPt] at h1
      rw [twoPt, ← hrdef, hω]
      linarith
    have d1 := hasDerivAt_curve t a one_pos cP
    have d2 := hasDerivAt_curve' t a one_pos cP 0
    have e0 : path t a 1 0 = t := by simp [path]
    have h1 := second_le d1 d2 one_pos (ω := ω) fun s hs => by
      have h2 := key s hs
      rw [twoPt_eq] at h2
      rw [e0]
      simpa using h2
    rw [bend, e0] at h1
    simp only [zero_div, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
      inv_one, one_mul, euler] at h1
    linarith
  · -- the values
    rw [map_sub, MvPolynomial.eval_C]
    change f₀ t - η ≤ P t - m₀
    have pt : ∀ z, (F t • (1 : C(Fin k → ℝ, ℝ)) - Λ • normC k) z ≤ shiftC F t z := fun z => by
      change F t * 1 - Λ * ‖z‖ ≤ F (t - z)
      have h1 := F3 t (t - z)
      rw [sub_sub_cancel] at h1
      linarith
    have h1 := hmono pt
    rw [map_sub, map_smul, map_smul, A1, smul_eq_mul, smul_eq_mul, mul_one, F1 t (by linarith), ← hPt] at h1
    simp only [hg] at h1
    linarith
  · -- the slope at the edge
    set β := P₀ / (R - 2) - 1 / k with hβ
    have hP2 : 0 ≤ P₀ / (R - 2) := div_nonneg hP₀ (by linarith)
    have hk1 : 1 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hk
    have hb := norm_unitQ_le i
    have key : ∀ s ∈ Set.Ioc (0 : ℝ) 1, P (t - s • unitQ i) ≤ P t + s * (β + (Λ + 1) * A (normC k)) := fun s hs => by
      have hsb : ‖s • unitQ i‖ ≤ s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
        exact mul_le_of_le_one_right hs.1.le hb
      have n1 := hp' (t - s • unitQ i) ((norm_sub_le _ _).trans (by linarith [hs.2]))
      have pt : ∀ z, shiftC F (t - s • unitQ i) z
          ≤ (shiftC F t + (s * β) • (1 : C(Fin k → ℝ, ℝ)) + (s * (Λ + 1)) • normC k) z := fun z => by
        change F (t - s • unitQ i - z) ≤ F (t - z) + s * β * 1 + s * (Λ + 1) * ‖z‖
        have hz := norm_nonneg z
        have hsΛ := mul_nonneg hs.1.le hΛ
        rcases le_or_gt ‖z‖ 1 with h1 | h1
        · have h2 : ‖t - z‖ ≤ R + 1 := (norm_sub_le _ _).trans (by linarith)
          have h3 : ‖t - s • unitQ i - z‖ ≤ R + 2 := by
            refine (norm_sub_le _ _).trans ?_
            linarith [norm_sub_le t (s • unitQ i), hs.2]
          rw [F1 _ (by linarith), F1 _ (by linarith)]
          have e : t - s • unitQ i - z
              = fun l => (t - z - s • Pi.single i 1 : Fin k → ℝ) l + s * (Pi.single i 1 : Fin k → ℝ) 0 := funext fun l => by
            simp only [unitQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have hz' : ∀ l, |z l| ≤ 1 := fun l => (norm_le_pi_norm z l).trans h1
          have h4 := hslope (t - z) i j (R - 2) s (by linarith) (by
            simp only [Pi.sub_apply]
            linarith [abs_le.1 (hz' i), abs_le.1 (hz' j)]) hs.1.le (by linarith [hs.2])
          simp only [hg]
          rw [e, hinv]
          have h5 := mul_nonneg (add_nonneg hsΛ hs.1.le) hz
          linarith
        · have h2 := F3 (t - s • unitQ i - z) (t - z)
          have e : t - s • unitQ i - z - (t - z) = -(s • unitQ i) := by abel
          rw [e, norm_neg] at h2
          have h3 := mul_le_mul_of_nonneg_left hsb hΛ
          have h4 := mul_le_mul_of_nonneg_left h1.le hsΛ
          have h5 := mul_nonneg hs.1.le (by linarith : 0 ≤ β + ‖z‖)
          linarith
      have h1 := hmono pt
      simp only [map_add, map_smul, smul_eq_mul, A1, mul_one, ← n1, ← hPt] at h1
      linarith
    -- the derivative along `-Q(e_i)`
    have h1 := ((cP.differentiable (by norm_num)) t).hasFDerivAt.hasLineDerivAt (-unitQ i)
    have h2 : Tendsto (fun s : ℝ => s⁻¹ • (P (t + (0 + s) • -unitQ i) - P (t + (0 : ℝ) • -unitQ i))) (𝓝[>] 0)
        (𝓝 (fderiv ℝ P t (-unitQ i))) :=
      (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
    have h3 : fderiv ℝ P t (-unitQ i) ≤ β + (Λ + 1) * A (normC k) := by
      refine le_of_tendsto h2 ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
      have h4 := key s hs
      rw [zero_add, zero_smul, add_zero, smul_neg, ← sub_eq_add_neg, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hs.1]
      linarith
    rw [map_neg] at h3
    linarith

end HorizonPrices
