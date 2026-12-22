/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.BodyLower
public import UnknownHorizon.Upper.Smooth

@[expose] public section

/-!
# The equality case for bodies

When the middle of the range is linear and `N²` is a quadratic form, one learner has the constant `γ`; no other body has
the price `γ`.
-/

open Real Finset Filter

namespace UnknownHorizon

/-! ## From a bound with a logarithm to the price -/

/-- `C √(1 + V) + A log(1 + V) + a` is `C √T + o(√T)` for `V ≤ T`. -/
theorem exists_littleO {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (a : ℝ) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun T : ℕ => √(T : ℝ)) ∧
      ∀ (T : ℕ) (V : ℝ), 0 ≤ V → V ≤ T → C * √(1 + V) + A * log (1 + V) + a ≤ C * √T + r T := by
  refine ⟨fun T => (C + a + A * log 2) + A * log T, ?_, fun T V hV0 hV => ?_⟩
  · have hT : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlog : (fun T : ℕ => log T) =o[atTop] fun T : ℕ => √(T : ℝ) := by
      have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto hT
      simpa only [Function.comp_def, ← sqrt_eq_rpow] using this
    refine Asymptotics.IsLittleO.add ?_ (hlog.const_mul_left A)
    refine Asymptotics.isLittleO_const_left.2 (Or.inr ?_)
    refine (tendsto_sqrt_atTop.comp hT).congr fun T => ?_
    simp [abs_of_nonneg (sqrt_nonneg _)]
  · have h1 : √(1 + V) ≤ √T + 1 := by
      rw [sqrt_le_left (by positivity)]
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      nlinarith [sq_sqrt hT0, sqrt_nonneg (T : ℝ)]
    have h2 : log (1 + V) ≤ log 2 + log T := by
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · have : V = 0 := le_antisymm (by simpa using hV) hV0
        simp [this, log_nonneg]
      · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
        rw [← log_mul (by norm_num) (by positivity)]
        exact log_le_log (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 hC
    have h4 := mul_le_mul_of_nonneg_left h2 hA
    linarith

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
  {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E}

theorem bodyEnergy_nonneg (g : ℕ → G) (T : ℕ) : 0 ≤ bodyEnergy B K g T := sum_nonneg fun _ _ => sq_nonneg _

theorem halfRange_nonneg (hne : K.Nonempty) (hb : BoundedOn B K) (g : G) : 0 ≤ halfRange B K g := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact (gain_body hb hx₀).N_nonneg g

theorem bodyEnergy_le (hne : K.Nonempty) (hb : BoundedOn B K) {g : ℕ → G} (hg : ∀ t, halfRange B K (g t) ≤ 1) (T : ℕ) :
    bodyEnergy B K g T ≤ T := by
  have : bodyEnergy B K g T ≤ ∑ t ∈ range T, (1 : ℝ) :=
    sum_le_sum fun t _ => pow_le_one₀ (halfRange_nonneg hne hb _) (hg t)
  simpa using this

theorem bodyAchieves_of_log (hne : K.Nonempty) (hb : BoundedOn B K) {C A a : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    {x : Learner G E} (hx : x.InSet K)
    (hR : ∀ g : ℕ → G, (∀ t, halfRange B K (g t) ≤ 1) → ∀ T : ℕ,
      bodyRegret B K x g T ≤ C * √(1 + bodyEnergy B K g T) + A * log (1 + bodyEnergy B K g T) + a) :
    BodyAchieves B K C := by
  obtain ⟨r, hr, h⟩ := exists_littleO hC hA a
  exact ⟨x, hx, r, hr, fun g hg T => (hR g hg T).trans (h T _ (bodyEnergy_nonneg g T) (bodyEnergy_le hne hb hg T))⟩

/-! ## The learner of the equality case -/

section Equality

variable (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K) {ℓ : G →ₗ[ℝ] ℝ}
  (hℓ : ∀ g, midRange B K g = ℓ g) {Q : LinearMap.BilinForm ℝ G} (hQs : Q.IsSymm)
  (hQ : ∀ g, Q g g = halfRange B K g ^ 2)

include hb hℓ in
/-- `a_y(g) = ℓ(g) - g(y)` is at most `N(g)`. -/
theorem abs_dev_le {y : E} (hy : y ∈ K) (g : G) : |ℓ g - B g y| ≤ halfRange B K g := by
  have h1 := infOn_le hb hy g
  have h2 := le_supOn hb hy g
  rw [← hℓ, abs_le, midRange, halfRange]
  constructor <;> linarith

include hne hℓ in
/-- The supremum of `a_y(S)` is `N(S)`. -/
theorem exists_dev_ge (S : G) {ζ : ℝ} (hζ : 0 < ζ) : ∃ y ∈ K, halfRange B K S - ζ ≤ ℓ S - B S y := by
  by_contra h
  push Not at h
  have h1 : infOn B K S + ζ ≤ infOn B K S := le_infOn hne fun y hy => by
    have h2 := h y hy
    rw [← hℓ, midRange, halfRange] at h2
    linarith
  linarith

include hQs hQ in
theorem halfRange_add_sq (S g : G) (θ : ℝ) :
    halfRange B K (S + θ • g) ^ 2 = halfRange B K S ^ 2 + 2 * θ * Q S g + θ ^ 2 * halfRange B K g ^ 2 := by
  rw [← hQ, ← hQ, ← hQ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hQs.eq S g]
  ring

include hne hb hℓ hQs hQ in
/-- A point that nearly norms `S` nearly represents `Q S`. -/
theorem inner_sub_dev_le {S : G} {y : E} (hy : y ∈ K) {θ : ℝ} (hθ : 0 < θ)
    (h : halfRange B K S - θ ^ 2 / (halfRange B K S + 1) ≤ ℓ S - B S y) {g : G} (hg : halfRange B K g ≤ 1) :
    Q S g - halfRange B K S * (ℓ g - B g y) ≤ 2 * θ := by
  set r := halfRange B K S with hr
  have hr0 : 0 ≤ r := halfRange_nonneg hne hb S
  have hg0 := halfRange_nonneg hne hb g
  have h1 := (le_abs_self _).trans (abs_dev_le hb hℓ hy (S + (-θ) • g))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 := halfRange_add_sq (B := B) (K := K) hQs hQ S g (-θ)
  set s := halfRange B K (S + (-θ) • g) with hs
  have h3 : r * s ≤ (r ^ 2 + s ^ 2) / 2 := by linarith [sq_nonneg (r - s)]
  have h4 := mul_le_mul_of_nonneg_left h1 hr0
  have h5 := mul_le_mul_of_nonneg_left h hr0
  have h6 : r * (θ ^ 2 / (r + 1)) ≤ θ ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg θ]
  have h7 : halfRange B K g ^ 2 ≤ 1 := pow_le_one₀ hg0 hg
  have h8 : θ * (Q S g - r * (ℓ g - B g y)) ≤ θ * (2 * θ) := by nlinarith
  exact le_of_mul_le_mul_left h8 hθ

include hc hne hb hℓ hQs hQ in
/-- A point near the centre, seen by all the losses at once. -/
theorem exists_centre {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ K, ∀ g, halfRange B K g ≤ 1 → |ℓ g - B g y| ≤ ε := by
  by_cases h0 : ∃ e : G, halfRange B K e = 1
  · obtain ⟨e, he⟩ := h0
    have hθ : 0 < ε / 2 := half_pos hε
    have he' : halfRange B K (-e) = 1 := by rw [halfRange_neg hne hb, he]
    obtain ⟨y₁, hy₁, h1⟩ := exists_dev_ge hne hℓ e
      (by rw [he]; positivity : 0 < (ε / 2) ^ 2 / (halfRange B K e + 1))
    obtain ⟨y₂, hy₂, h2⟩ := exists_dev_ge hne hℓ (-e)
      (by rw [he']; positivity : 0 < (ε / 2) ^ 2 / (halfRange B K (-e) + 1))
    refine ⟨(1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂, hc hy₁ hy₂ (by norm_num) (by norm_num) (by norm_num), ?_⟩
    have key : ∀ g, halfRange B K g ≤ 1 →
        ℓ g - B g ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) ≤ ε := fun g hg => by
      have hg' : halfRange B K (-g) ≤ 1 := by rwa [halfRange_neg hne hb]
      have k1 := inner_sub_dev_le hne hb hℓ hQs hQ hy₁ hθ h1 hg'
      have k2 := inner_sub_dev_le hne hb hℓ hQs hQ hy₂ hθ h2 hg'
      rw [he] at k1
      rw [he'] at k2
      simp only [map_neg, LinearMap.neg_apply, map_add, map_smul, smul_eq_mul] at k1 k2 ⊢
      linarith
    intro g hg
    rw [abs_le]
    refine ⟨?_, key g hg⟩
    have h3 := key (-g) (by rwa [halfRange_neg hne hb])
    rw [map_neg, map_neg, LinearMap.neg_apply] at h3
    linarith
  · obtain ⟨y, hy⟩ := hne
    have hG := gain_body hb hy
    refine ⟨y, hy, fun g _ => (abs_dev_le hb hℓ hy g).trans ?_⟩
    have : halfRange B K g = 0 := by
      by_contra h
      exact h0 (hG.exists_unit h)
    rw [this]
    exact hε.le

end Equality

/-- The learner of the equality case, with its explicit bound. -/
theorem body_equality_learner (hc : Convex ℝ K) (hne : K.Nonempty) (hb : BoundedOn B K)
    (hO : ∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g, midRange B K g = ℓ g)
    (hQ : ∃ Q : LinearMap.BilinForm ℝ G, Q.IsSymm ∧ ∀ g, Q g g = halfRange B K g ^ 2) :
    ∃ x : Learner G E, x.InSet K ∧
      ∀ g : ℕ → G, (∀ t, halfRange B K (g t) ≤ 1) → ∀ T : ℕ,
        bodyRegret B K x g T ≤ gamma * √(1 + bodyEnergy B K g T)
          + 2 * gamma ^ 2 / 3 * log (1 + bodyEnergy B K g T) + 1 - c := by
  obtain ⟨ℓ, hℓ⟩ := hO
  obtain ⟨Q, hQs, hQ⟩ := hQ
  have hγ := gamma_pos
  -- the errors
  set θ : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t / (4 * gamma + 4) with hθd
  have hθ : ∀ t, 0 < θ t := fun t => by positivity
  have hr0 : ∀ S : G, 0 ≤ halfRange B K S := halfRange_nonneg hne hb
  choose z hz hzS using fun (t : ℕ) (S : G) => exists_dev_ge hne hℓ S
    (by have := hr0 S; have := hθ t; positivity : 0 < θ t ^ 2 / (halfRange B K S + 1))
  choose y hy hyc using fun t : ℕ => exists_centre hc hne hb hℓ hQs hQ (hθ t)
  set p : ∀ t : ℕ, (Fin t → G) → ℝ := fun t past =>
    slope (halfRange B K (∑ i, past i) / √(1 + ∑ i, halfRange B K (past i) ^ 2)) with hp
  have hp0 : ∀ t past, 0 ≤ p t past := fun t past => slope_nonneg (by have := hr0 (∑ i, past i); positivity)
  have hp1 : ∀ t past, p t past ≤ 1 := fun t past => slope_le_one _
  refine ⟨fun t past => (1 - p t past) • y t + p t past • z t (∑ i, past i), fun t past =>
    hc (hy t) (hz _ _) (by linarith [hp1 t past]) (hp0 t past) (by ring), fun g hg T => ?_⟩
  have hs : ∀ t, ∑ s ∈ range (t + 1), g s = ∑ s ∈ range t, g s + g t := fun t => sum_range_succ _ _
  obtain ⟨x₀, hx₀⟩ := hne
  have hG := gain_body hb hx₀
  have hne : K.Nonempty := ⟨x₀, hx₀⟩
  have h := scalar_regret (D := 1) le_rfl (r := fun t => halfRange B K (∑ s ∈ range t, g s))
    (a := fun t => halfRange B K (g t))
    (J := fun t => halfRange B K (∑ s ∈ range t, g s) * (ℓ (g t) - B (g t) (z t (∑ s ∈ range t, g s))))
    (E := fun t => 4 * θ t)
    (by simp [hG.N_zero]) (fun t => hr0 _)
    (fun t => by
      simp only [hs]
      have h1 := hG.N_add_le (∑ s ∈ range t, g s) (g t)
      have h2 := hG.N_add_le (∑ s ∈ range t, g s + g t) (-g t)
      rw [add_neg_cancel_right, hG.N_neg] at h2
      rw [abs_le]
      constructor <;> linarith)
    hg (fun t => by have := hθ t; positivity)
    (fun t => by
      rw [abs_mul, abs_of_nonneg (hr0 _)]
      exact mul_le_mul_of_nonneg_left (abs_dev_le hb hℓ (hz _ _) _) (hr0 _))
    (fun t => by
      simp only [hs]
      have h1 := halfRange_add_sq (B := B) (K := K) hQs hQ (∑ s ∈ range t, g s) (g t) 1
      have h2 := inner_sub_dev_le hne hb hℓ hQs hQ (hz t (∑ s ∈ range t, g s)) (hθ t) (hzS _ _) (hg t)
      rw [one_smul] at h1
      linarith) T
  simp only [one_mul, sqrt_one, mul_one] at h
  -- the errors add up to at most `1`
  have hE : ∑ t ∈ range T, gamma * (4 * θ t) / 2 + ∑ t ∈ range T, θ t ≤ 1 := by
    rw [← sum_add_distrib]
    have e : ∀ t : ℕ, gamma * (4 * θ t) / 2 + θ t = (1 / 2 : ℝ) ^ t * ((2 * gamma + 1) / (4 * gamma + 4)) :=
      fun t => by simp only [hθd]; field_simp; ring
    rw [sum_congr rfl fun t _ => e t, ← sum_mul]
    have h1 := sum_geometric_two_le T
    have h2 : (2 * gamma + 1) / (4 * gamma + 4) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 : 0 ≤ (2 * gamma + 1) / (4 * gamma + 4) := by positivity
    calc (∑ i ∈ range T, (1 / 2 : ℝ) ^ i) * ((2 * gamma + 1) / (4 * gamma + 4)) ≤ 2 * (1 / 2) :=
          mul_le_mul h1 h2 h3 zero_le_two
      _ = 1 := by norm_num
  -- the regret
  have hreg : bodyRegret B K (fun t past => (1 - p t past) • y t + p t past • z t (∑ i, past i)) g T
      ≤ ∑ t ∈ range T, -(slope (halfRange B K (∑ s ∈ range t, g s)
          / √(1 + ∑ s ∈ range t, halfRange B K (g s) ^ 2))
          * (halfRange B K (∑ s ∈ range t, g s) * (ℓ (g t) - B (g t) (z t (∑ s ∈ range t, g s)))
            / halfRange B K (∑ s ∈ range t, g s))) + halfRange B K (∑ t ∈ range T, g t) + ∑ t ∈ range T, θ t := by
    have e1 : infOn B K (∑ t ∈ range T, g t) = ℓ (∑ t ∈ range T, g t) - halfRange B K (∑ t ∈ range T, g t) := by
      rw [← hℓ, midRange, halfRange]; ring
    rw [bodyRegret, e1, map_sum, sub_sub_eq_add_sub, add_sub_right_comm, ← sum_sub_distrib, add_right_comm,
      ← sum_add_distrib]
    refine add_le_add_left (sum_le_sum fun t _ => ?_) _
    have f1 : ∑ i : Fin t, g i = ∑ s ∈ range t, g s := Fin.sum_univ_eq_sum_range (fun s => g s) t
    have f2 : ∑ i : Fin t, halfRange B K (g i) ^ 2 = ∑ s ∈ range t, halfRange B K (g s) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun s => halfRange B K (g s) ^ 2) t
    have h1 := (abs_le.1 (hyc t (g t) (hg t))).1
    have h2 := hp0 t fun i => g i
    have h3 := hp1 t fun i => g i
    have h4 : p t (fun i => g i) = slope (halfRange B K (∑ s ∈ range t, g s)
        / √(1 + ∑ s ∈ range t, halfRange B K (g s) ^ 2)) := by simp only [hp]; rw [f1, f2]
    rw [← h4]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [f1]
    have h5 : p t (fun i => g i) * (halfRange B K (∑ s ∈ range t, g s)
          * (ℓ (g t) - B (g t) (z t (∑ s ∈ range t, g s))) / halfRange B K (∑ s ∈ range t, g s))
        = p t (fun i => g i) * (ℓ (g t) - B (g t) (z t (∑ s ∈ range t, g s))) := by
      rcases (hr0 (∑ s ∈ range t, g s)).eq_or_lt with h0 | h0
      · rw [h4, ← h0]; simp
      · rw [mul_div_cancel_left₀ _ h0.ne']
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - p t fun i => g i)
    have h7 : (1 - p t fun i => g i) * θ t ≤ θ t := mul_le_of_le_one_left (hθ t).le (by linarith)
    linarith
  rw [bodyEnergy]
  linarith

/-! ## The bodies of price `γ` -/

/-- **The bodies of least price**: the price is at least `γ`, with equality if and only if the middle of the range is
linear and `N²` is a quadratic form. -/
theorem K1 (hc : Convex ℝ K) (hb : BoundedOn B K) (hn : NotConst B K) :
    (gamma : EReal) ≤ bodyPrice B K ∧
      (bodyPrice B K = (gamma : EReal) ↔
        (∃ ℓ : G →ₗ[ℝ] ℝ, ∀ g, midRange B K g = ℓ g) ∧
          ∃ Q : LinearMap.BilinForm ℝ G, Q.IsSymm ∧ ∀ g, Q g g = halfRange B K g ^ 2) := by
  have hne := hn.nonempty
  have hγ := gamma_pos
  have hle := bodyLower_le_price hb hn
  have ha := asymmetry_nonneg (B := B) (K := K)
  have h1 : gamma ≤ bodyLower B K := le_trans (by nlinarith) (le_max_left _ _)
  have h2 : (gamma : EReal) ≤ bodyPrice B K := (EReal.coe_le_coe_iff.2 h1).trans hle
  refine ⟨h2, fun h => ?_, fun ⟨hO, hQ⟩ => le_antisymm ?_ h2⟩
  · rw [h, EReal.coe_le_coe_iff] at hle
    have h3 := (le_max_left _ _).trans hle
    have h4 := (le_max_right _ _).trans hle
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨e, he⟩ := exists_unit_of_notConst hb hn
    have h5 : 0 ≤ bodyDefect B K := (gain_body hb hx₀).defect_nonneg he
    refine ⟨(asymmetry_eq_zero_iff ⟨x₀, hx₀⟩ hb).1 (le_antisymm ?_ ha), (bodyDefect_eq_zero_iff hb hn).1 ?_⟩
    · by_contra hlt
      push Not at hlt
      nlinarith
    · by_contra hlt
      have h6 := rpow_pos_of_pos (lt_of_le_of_ne h5 (Ne.symm hlt)) (3 / 2 : ℝ)
      linarith
  · obtain ⟨x, hx, hR⟩ := body_equality_learner hc hne hb hO hQ
    exact iInf₂_le gamma (bodyAchieves_of_log hne hb hγ.le (by positivity : 0 ≤ 2 * gamma ^ 2 / 3) (a := 1 - c) hx
      fun g hg T => (hR g hg T).trans (by linarith))

end UnknownHorizon
