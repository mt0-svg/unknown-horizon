/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.BodyUpper
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-!
# Experts with costs in `[0, 1]`

The simplex as a body: `N` is half of the largest cost less the smallest, `α ≥ (k - 2)/k`
by a mean over the losses `(1, …, 1 - k, …, 1)`, and the comparison with an ellipsoid (`body_upper`) holds with
`b/a = 4/3` for `k = 3`.
-/

-- the statements use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset Filter

namespace UnknownHorizon

variable {k : ℕ}

/-! ## The simplex as a body -/

section Simplex

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {B : G →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ}

theorem single_mem_simplex (i : Fin k) : (Pi.single i 1 : Fin k → ℝ) ∈ stdSimplex ℝ (Fin k) :=
  single_mem_stdSimplex ℝ i

theorem apply_simplex (g : G) (x : Fin k → ℝ) : B g x = ∑ i, x i * B g (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem boundedOn_simplex : BoundedOn B (stdSimplex ℝ (Fin k)) := fun g => by
  refine ⟨∑ i, |B g (Pi.single i 1)|, fun x hx => ?_⟩
  rw [apply_simplex]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hx.1 i)]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [← hx.2]
  exact single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)

theorem infOn_simplex [NeZero k] (g : G) :
    infOn B (stdSimplex ℝ (Fin k)) g = ⨅ i, B g (Pi.single i 1) := by
  refine le_antisymm (le_ciInf fun i => infOn_le boundedOn_simplex (single_mem_simplex i) g)
    (le_infOn ⟨_, single_mem_simplex 0⟩ fun x hx => ?_)
  rw [apply_simplex]
  have h1 : ∑ i, x i * (⨅ i, B g (Pi.single i 1)) = ⨅ i, B g (Pi.single i 1) := by
    rw [← sum_mul, hx.2, one_mul]
  rw [← h1]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range _).bddBelow i) (hx.1 i)

theorem supOn_simplex [NeZero k] (g : G) :
    supOn B (stdSimplex ℝ (Fin k)) g = ⨆ i, B g (Pi.single i 1) := by
  refine le_antisymm (supOn_le ⟨_, single_mem_simplex 0⟩ fun x hx => ?_)
    (ciSup_le fun i => le_supOn boundedOn_simplex (single_mem_simplex i) g)
  rw [apply_simplex]
  have h1 : ∑ i, x i * (⨆ i, B g (Pi.single i 1)) = ⨆ i, B g (Pi.single i 1) := by
    rw [← sum_mul, hx.2, one_mul]
  rw [← h1]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => B g (Pi.single i 1))
    (Set.finite_range _).bddAbove i) (hx.1 i)

theorem iInf_add_const [NeZero k] (f : Fin k → ℝ) (a : ℝ) : ⨅ i, (f i + a) = (⨅ i, f i) + a := by
  refine le_antisymm ?_ (le_ciInf fun i => add_le_add_left (ciInf_le (Set.finite_range f).bddBelow i) a)
  rw [← sub_le_iff_le_add]
  exact le_ciInf fun i => sub_le_iff_le_add.2 (ciInf_le (Set.finite_range fun i => f i + a).bddBelow i)

/-- The regret for costs `ℓ` that are, up to a constant in each round, `1/r` times the losses `g`. -/
theorem expertRegret_eq [NeZero k] {p : Learner (Fin k → ℝ) (Fin k → ℝ)}
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) {x : Learner G (Fin k → ℝ)}
    {g : ℕ → G} {ℓ : ℕ → Fin k → ℝ} {m : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : ∀ t, x t (fun j => g j) = p t (fun j => ℓ j))
    (hg : ∀ t i, B (g t) (Pi.single i 1) = r * ℓ t i + m t) (T : ℕ) :
    bodyRegret B (stdSimplex ℝ (Fin k)) x g T = r * expertRegret p ℓ T := by
  have h1 : ∀ t, B (g t) (x t fun j => g j) = r * ∑ i, p t (fun j => ℓ j) i * ℓ t i + m t := fun t => by
    rw [hx, apply_simplex, mul_sum]
    have h2 : m t = ∑ i, p t (fun j => ℓ j) i * m t := by rw [← sum_mul, (hp t _).2, one_mul]
    conv_rhs => rw [h2]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hg]; ring
  have h2 : infOn B (stdSimplex ℝ (Fin k)) (∑ t ∈ range T, g t)
      = r * (⨅ i, ∑ t ∈ range T, ℓ t i) + ∑ t ∈ range T, m t := by
    rw [infOn_simplex]
    have h3 : ∀ i, B (∑ t ∈ range T, g t) (Pi.single i 1) = r * ∑ t ∈ range T, ℓ t i + ∑ t ∈ range T, m t :=
      fun i => by
        rw [map_sum, LinearMap.sum_apply, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun t _ => hg t i
    simp only [h3]
    rw [Real.mul_iInf_of_nonneg hr.le, iInf_add_const]
  rw [bodyRegret, h2, expertRegret, sum_congr rfl fun t _ => h1 t, sum_add_distrib, ← mul_sum]
  ring

end Simplex

/-! ## The lower bound -/

/-- What `x` pays for the costs `g`. -/
def costPairing (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun g x => ∑ i, x i * g i)
    (fun g g' x => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun r g x => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)
    (fun g x x' => by simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (fun r g x => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring)

theorem costPairing_single (g : Fin k → ℝ) (i : Fin k) : costPairing k g (Pi.single i 1) = g i := by
  simp [costPairing, Pi.single_apply]

/-- The loss `(1, …, 1 - k, …, 1)`. -/
noncomputable def spike (k : ℕ) (i : Fin k) : Fin k → ℝ := fun j => if j = i then 1 - k else 1

theorem sum_spike : ∑ i, spike k i = 0 := by
  funext j
  rw [Finset.sum_apply]
  simp only [spike, sum_ite, sum_const, nsmul_eq_mul, Pi.zero_apply]
  have h1 : (univ.filter fun i : Fin k => j = i).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨j, by ext i; simp [eq_comm]⟩
  have h2 : (univ.filter fun i : Fin k => ¬ j = i).card = k - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i => j = i)
    rw [h1, card_univ, Fintype.card_fin] at this
    omega
  rw [h1, h2]
  have : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
  push_cast [Nat.cast_sub this]
  ring

theorem range_spike (hk : 2 ≤ k) (i : Fin k) :
    (⨆ j, spike k i j) = 1 ∧ (⨅ j, spike k i j) = 1 - k := by
  have : NeZero k := ⟨by omega⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ∀ j, spike k i j ≤ 1 := fun j => by
    unfold spike
    split_ifs <;> linarith
  have h2 : ∀ j, 1 - (k : ℝ) ≤ spike k i j := fun j => by
    unfold spike
    split_ifs <;> linarith
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    exact exists_ne i
  constructor
  · refine le_antisymm (ciSup_le h1) ?_
    have := le_ciSup (Set.finite_range (spike k i)).bddAbove j
    rwa [show spike k i j = 1 by simp [spike, hj]] at this
  · refine le_antisymm ?_ (le_ciInf h2)
    have := ciInf_le (Set.finite_range (spike k i)).bddBelow i
    rwa [show spike k i i = 1 - k by simp [spike]] at this

/-- `α ≥ (k - 2)/k` for the simplex with `k` vertices. -/
theorem asymmetry_simplex (hk : 2 ≤ k) :
    ((k : ℝ) - 2) / k ≤ asymmetry (costPairing k) (stdSimplex ℝ (Fin k)) := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hb : BoundedOn (costPairing k) (stdSimplex ℝ (Fin k)) := boundedOn_simplex
  have hne : (stdSimplex ℝ (Fin k)).Nonempty := ⟨_, single_mem_simplex 0⟩
  have hN : ∀ i, halfRange (costPairing k) (stdSimplex ℝ (Fin k)) (spike k i) = k / 2 := fun i => by
    rw [halfRange, supOn_simplex, infOn_simplex]
    simp only [costPairing_single]
    rw [(range_spike hk i).1, (range_spike hk i).2]
    ring
  have hM : ∀ i, midRange (costPairing k) (stdSimplex ℝ (Fin k)) (spike k i) = (2 - k) / 2 := fun i => by
    rw [midRange, supOn_simplex, infOn_simplex]
    simp only [costPairing_single]
    rw [(range_spike hk i).1, (range_spike hk i).2]
    ring
  refine le_csInf ⟨1, zero_le_one, (costPairing k).flip (Pi.single 0 1), fun g => ?_⟩ ?_
  · have h1 := infOn_le hb (single_mem_simplex 0) g
    have h2 := le_supOn hb (single_mem_simplex 0) g
    rw [LinearMap.flip_apply, one_mul, abs_le, midRange, halfRange]
    constructor <;> linarith
  · rintro β ⟨hβ, ℓ, hℓ⟩
    have h1 : ∑ i, ℓ (spike k i) = 0 := by rw [← map_sum, sum_spike, map_zero]
    have h2 : ∀ i, ((k : ℝ) - 2) / 2 + ℓ (spike k i) ≤ β * (k / 2) := fun i => by
      have := (abs_le.1 (hℓ (spike k i))).1
      rw [hM, hN] at this
      linarith
    have h3 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin k))) => h2 i
    rw [sum_add_distrib, h1, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      add_zero] at h3
    rw [div_le_iff₀ hk0]
    have h4 := le_of_mul_le_mul_left h3 hk0
    linarith

/-- Half of a sequence. -/
theorem le_limsup_half {f : ℕ → ℝ} {b : ℝ} (h : (b : EReal) ≤ limsup (fun T => ((f T : ℝ) : EReal)) atTop) :
    ((b / 2 : ℝ) : EReal) ≤ limsup (fun T => ((f T / 2 : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt fun z hz => ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  refine hr1.trans_le (le_limsup_of_frequently_le ?_)
  have h1 : ((2 * r : ℝ) : EReal) < limsup (fun T => ((f T : ℝ) : EReal)) atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith [EReal.coe_lt_coe_iff.1 hr2])) h
  refine (frequently_lt_of_lt_limsup (by isBoundedDefault) h1).mono fun T hT => ?_
  rw [EReal.coe_le_coe_iff]
  linarith [EReal.coe_lt_coe_iff.1 hT]

/-- `k ≥ 2` experts, lower bound `γ (k - 1) / k`. -/
theorem experts_limsup {k : ℕ} (hk : 2 ≤ k) (p : Learner (Fin k → ℝ) (Fin k → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) :
    ∃ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) ∧
      ((gamma * (k - 1) / k : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set K := stdSimplex ℝ (Fin k) with hK
  have hb : BoundedOn (costPairing k) K := boundedOn_simplex
  have hn : NotConst (costPairing k) K := by
    have h2 : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin k)
    refine ⟨Pi.single i 1, _, single_mem_simplex i, _, single_mem_simplex j, ?_⟩
    rw [costPairing_single, costPairing_single, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
    exact one_ne_zero
  set cost : (Fin k → ℝ) → Fin k → ℝ := fun g i => (g i - infOn (costPairing k) K g) / 2 with hcost
  obtain ⟨g, hg, h⟩ := body_limsup hb hn (fun t past => p t fun j => cost (past j)) fun t past => hp t _
  refine ⟨fun t => cost (g t), fun t i => ?_, ?_⟩
  · have h1 := infOn_le hb (single_mem_simplex i) (g t)
    have h2 := le_supOn hb (single_mem_simplex i) (g t)
    have h3 := hg t
    rw [costPairing_single] at h1 h2
    rw [halfRange] at h3
    simp only [hcost]
    constructor <;> linarith
  · have h1 : ∀ T : ℕ, expertRegret p (fun t => cost (g t)) T / √T
        = bodyRegret (costPairing k) K (fun t past => p t fun j => cost (past j)) g T / √T / 2 := fun T => by
      rw [expertRegret_eq (B := costPairing k) hp (x := fun t past => p t fun j => cost (past j)) (g := g)
        (ℓ := fun t => cost (g t)) (m := fun t => infOn (costPairing k) K (g t)) two_pos (fun t => rfl)
        (fun t i => by rw [costPairing_single]; simp only [hcost]; ring)]
      ring
    simp only [h1]
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_limsup_half h)
    have h2 := asymmetry_simplex hk
    have h3 : gamma * (1 + ((k : ℝ) - 2) / k) ≤ bodyLower (costPairing k) K :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) gamma_pos.le) (le_max_left _ _)
    have h4 : gamma * (k - 1) / k = gamma * (1 + ((k : ℝ) - 2) / k) / 2 := by field_simp; ring
    rw [h4]
    linarith

/-- Three experts, lower bound `2γ/3`. -/
theorem three_experts_lower (p : Learner (Fin 3 → ℝ) (Fin 3 → ℝ))
    (hp : ∀ (t : ℕ) (past : Fin t → Fin 3 → ℝ), p t past ∈ stdSimplex ℝ (Fin 3)) :
    ∃ ℓ : ℕ → Fin 3 → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) ∧
      ((2 * gamma / 3 : ℝ) : EReal) ≤
        limsup (fun T : ℕ => ((expertRegret p ℓ T / √T : ℝ) : EReal)) atTop := by
  obtain ⟨ℓ, h1, h2⟩ := experts_limsup (by norm_num) p hp
  refine ⟨ℓ, h1, le_trans (le_of_eq ?_) h2⟩
  congr 1
  push_cast
  ring

/-! ## The upper bound for three experts -/

/-- `d_i = s_i - (s_0 + s_1 + s_2)/3`. -/
theorem sq_dev_le (s : Fin 3 → ℝ) {r : ℝ} (h : ∀ i j, s i - s j ≤ r) :
    ∑ i, (s i - (∑ j, s j) / 3) ^ 2 ≤ 2 / 3 * r ^ 2 := by
  simp only [Fin.sum_univ_three]
  have h01 := h 0 1
  have h10 := h 1 0
  have h12 := h 1 2
  have h21 := h 2 1
  have h02 := h 0 2
  have h20 := h 2 0
  rcases le_total (s 0) (s 1) with a | a <;> rcases le_total (s 1) (s 2) with b | b <;>
    rcases le_total (s 0) (s 2) with c' | c' <;>
    nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 c'),
      mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 c'), sq_nonneg (r - (s 0 - s 1)), sq_nonneg (r - (s 1 - s 2))]

theorem dev_sq_le (s : Fin 3 → ℝ) (i : Fin 3) :
    (s i - (∑ j, s j) / 3) ^ 2 ≤ 2 / 3 * ∑ i, (s i - (∑ j, s j) / 3) ^ 2 := by
  simp only [Fin.sum_univ_three]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (s 0 - s 1), sq_nonneg (s 1 - s 2), sq_nonneg (s 0 - s 2)]

/-- The coordinates of a form less their mean. -/
noncomputable def devMap : StrongDual ℝ (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun S := WithLp.toLp 2 fun i => S (Pi.single i 1) - (∑ j, S (Pi.single j 1)) / 3
  map_add' S S' := by
    ext i
    simp [sum_add_distrib]
    ring
  map_smul' r S := by
    ext i
    simp [← mul_sum]
    ring

/-- Three experts, upper bound: `body_upper` with `b / a = 4 / 3`, halved. -/
theorem three_experts_upper :
    ∃ p : Learner (Fin 3 → ℝ) (Fin 3 → ℝ),
      (∀ (t : ℕ) (past : Fin t → Fin 3 → ℝ), p t past ∈ stdSimplex ℝ (Fin 3)) ∧
      ∀ ℓ : ℕ → Fin 3 → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤
          2 * gamma / 3 * √(1 + T) + 4 * gamma ^ 2 / 9 * log (1 + T) - 2 * c / 3 := by
  set K := stdSimplex ℝ (Fin 3) with hK
  set B := topDualPairing ℝ (Fin 3 → ℝ) with hB
  have hb : BoundedOn B K := boundedOn_simplex
  have hne : K.Nonempty := ⟨_, single_mem_simplex 0⟩
  set z : Fin 3 → ℝ := fun _ => 1 / 3 with hz
  have hzK : z ∈ K := ⟨fun i => by simp [hz], by simp [hz]⟩
  have hsum : ∀ (S : StrongDual ℝ (Fin 3 → ℝ)) x, S x = ∑ i, x i * S (Pi.single i 1) := fun S x =>
    apply_simplex (B := B) S x
  have hnorm : ∀ S, ‖devMap S‖ ^ 2 = ∑ i, (S (Pi.single i 1) - (∑ j, S (Pi.single j 1)) / 3) ^ 2 := fun S => by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hab : √(2 / 3) / √(3 / 8) = 4 / 3 := by
    rw [← sqrt_div (by norm_num), show (2 / 3 / (3 / 8) : ℝ) = (4 / 3) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  obtain ⟨x, hx, h⟩ := body_upper (convex_stdSimplex ℝ (Fin 3)) (isCompact_stdSimplex ℝ (Fin 3)) devMap hzK
    (a := √(3 / 8)) (b := √(2 / 3)) (by positivity) (by positivity)
    (fun S y hy => by
      set s : Fin 3 → ℝ := fun i => S (Pi.single i 1) with hs
      have h1 : S z - S y = ∑ i, y i * -(s i - (∑ j, s j) / 3) := by
        rw [hsum S z, hsum S y]
        have h2 : ∑ i, y i * -(s i - (∑ j, s j) / 3) = (∑ i, y i) * ((∑ j, s j) / 3) - ∑ i, y i * s i := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [h2, hy.2, one_mul, sum_div]
        congr 1
        exact sum_congr rfl fun i _ => by simp only [hz, hs]; ring
      have h3 : ∀ i, -(s i - (∑ j, s j) / 3) ≤ √(2 / 3) * ‖devMap S‖ := fun i => by
        refine le_trans (neg_le_abs _) (abs_le_of_sq_le_sq ?_ (by positivity))
        rw [mul_pow, sq_sqrt (by norm_num), hnorm]
        exact dev_sq_le s i
      rw [h1]
      calc ∑ i, y i * -(s i - (∑ j, s j) / 3) ≤ ∑ i, y i * (√(2 / 3) * ‖devMap S‖) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h3 i) (hy.1 i)
        _ = √(2 / 3) * ‖devMap S‖ := by rw [← sum_mul, hy.2, one_mul])
    (fun S => by
      have h0 := halfRange_nonneg hne hb S
      refine le_of_sq_le_sq ?_ h0
      rw [mul_pow, sq_sqrt (by norm_num), hnorm]
      have h1 := (halfRange_le_iff hne hb S _).1 le_rfl
      have h2 := sq_dev_le (fun i => S (Pi.single i 1)) (r := 2 * halfRange B K S)
        fun i j => h1 _ (single_mem_simplex i) _ (single_mem_simplex j)
      linarith)
  -- the losses of the costs
  let L : (Fin 3 → ℝ) → StrongDual ℝ (Fin 3 → ℝ) := fun ℓ =>
    ∑ i, (2 * ℓ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have hL : ∀ ℓ i, L ℓ (Pi.single i 1) = 2 * ℓ i := fun ℓ i => by
    simp only [L]
    rw [_root_.sum_apply]
    simp [Pi.single_apply]
  refine ⟨fun t past => x t fun j => L (past j), fun t past => hx t _, fun ℓ hℓ T => ?_⟩
  have h1 : ∀ t, halfRange B K (L (ℓ t)) ≤ 1 := fun t => by
    have h2 : supOn B K (L (ℓ t)) ≤ 2 := by
      rw [supOn_simplex]
      refine ciSup_le fun i => ?_
      have := (hℓ t i).2
      rw [hB, topDualPairing_apply, hL]
      linarith
    have h3 : 0 ≤ infOn B K (L (ℓ t)) := by
      rw [infOn_simplex]
      refine le_ciInf fun i => ?_
      have := (hℓ t i).1
      rw [hB, topDualPairing_apply, hL]
      linarith
    rw [halfRange]
    linarith
  have h2 := h (fun t => L (ℓ t)) h1 T
  have h3 := expertRegret_eq (B := B) (p := fun t past => x t fun j => L (past j)) (fun t past => hx t _)
    (x := x) (g := fun t => L (ℓ t)) (ℓ := ℓ) (m := fun _ => 0) two_pos (fun t => rfl)
    (fun t i => by rw [hB, topDualPairing_apply, hL, add_zero]) T
  have hV0 : 0 ≤ bodyEnergy B K (fun t => L (ℓ t)) T := bodyEnergy_nonneg _ _
  have hV : bodyEnergy B K (fun t => L (ℓ t)) T ≤ T := bodyEnergy_le hne hb h1 T
  rw [hab] at h2
  have h4 : √(1 + bodyEnergy B K (fun t => L (ℓ t)) T) ≤ √(1 + T) := sqrt_le_sqrt (by linarith)
  have h5 : log (1 + bodyEnergy B K (fun t => L (ℓ t)) T) ≤ log (1 + T) := log_le_log (by linarith) (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h4 gamma_pos.le
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * gamma ^ 2 / 3)
  have h8 : 2 * expertRegret (fun t past => x t fun j => L (past j)) ℓ T
      ≤ 4 / 3 * (gamma * √(1 + T) + 2 * gamma ^ 2 / 3 * log (1 + T) - c) :=
    (h3.symm.le.trans h2).trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
  linarith

end UnknownHorizon
