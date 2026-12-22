/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.DefsPrices
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# From costs in `{0, 1}` to costs in `[0, 1]`

The mean over random roundings, without probability. A cost vector `ℓ` in `[0, 1]^k` is the mean of the vectors `1_A` with the
weights `π_A(ℓ) = ∏_{i ∈ A} ℓ_i ∏_{i ∉ A} (1 - ℓ_i)`. The functional `avg ℓ t` is the mean, over the sums of `t` such vectors,
one for each past cost. A family of plays and a potential for the costs `1_A` give a learner for all the costs (`exists_learner`).
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset UnknownHorizon

namespace HorizonPrices

variable {k : ℕ}

/-- `1_A`. -/
def one (A : Finset (Fin k)) : Fin k → ℝ := fun i => if i ∈ A then 1 else 0

/-- The weight of `A`. -/
noncomputable def weight (ℓ : Fin k → ℝ) (A : Finset (Fin k)) : ℝ := (∏ i ∈ A, ℓ i) * ∏ i ∈ univ \ A, (1 - ℓ i)

theorem weight_nonneg {ℓ : Fin k → ℝ} (h : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1) (A : Finset (Fin k)) : 0 ≤ weight ℓ A :=
  mul_nonneg (prod_nonneg fun i _ => (h i).1) (prod_nonneg fun i _ => sub_nonneg.2 (h i).2)

theorem sum_weight (ℓ : Fin k → ℝ) : ∑ A, weight ℓ A = 1 := by
  have h := prod_add ℓ (fun i => 1 - ℓ i) univ
  rw [powerset_univ] at h
  rw [← prod_eq_one (s := univ) (f := fun i => ℓ i + (1 - ℓ i)) fun i _ => add_sub_cancel _ _, h]
  rfl

/-- The mean of `1_A` is `ℓ`. -/
theorem sum_weight_one (ℓ : Fin k → ℝ) (i : Fin k) : ∑ A, weight ℓ A * one A i = ℓ i := by
  have h := prod_add ℓ (fun j => if j = i then 0 else 1 - ℓ j) univ
  rw [powerset_univ] at h
  have h1 : ∏ j, (ℓ j + if j = i then 0 else 1 - ℓ j) = ℓ i := by
    rw [prod_eq_single i (fun j _ hj => by rw [ite_eq_right hj]; ring) fun hi => absurd (mem_univ i) hi, ite_eq_left rfl,
      add_zero]
  rw [← h1, h]
  refine sum_congr rfl fun A _ => ?_
  by_cases hA : i ∈ A
  · rw [weight, one, ite_eq_left hA, mul_one]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [ite_eq_right]
    rintro rfl
    exact (mem_sdiff.1 hj).2 hA
  · have h0 : ∏ j ∈ univ \ A, (if j = i then (0 : ℝ) else 1 - ℓ j) = 0 :=
      prod_eq_zero (mem_sdiff.2 ⟨mem_univ i, hA⟩) (ite_eq_left rfl)
    rw [one, ite_eq_right hA, mul_zero, h0, mul_zero]

/-- One round: `g` becomes the mean of `g(L + 1_A)`. -/
noncomputable def round (ℓ : Fin k → ℝ) : ((Fin k → ℝ) → ℝ) →ₗ[ℝ] (Fin k → ℝ) → ℝ :=
  ∑ A, weight ℓ A • LinearMap.funLeft ℝ ℝ fun L => L + one A

theorem round_apply (ℓ : Fin k → ℝ) (g : (Fin k → ℝ) → ℝ) (L : Fin k → ℝ) :
    round ℓ g L = ∑ A, weight ℓ A * g (L + one A) := by
  simp [round, LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply]

/-- The mean of `g` over the sums of `t` vectors `1_A`. -/
noncomputable def avg (ℓ : ℕ → Fin k → ℝ) : ℕ → ((Fin k → ℝ) → ℝ) →ₗ[ℝ] ℝ
  | 0 => LinearMap.proj 0
  | t + 1 => avg ℓ t ∘ₗ round (ℓ t)

theorem avg_zero (ℓ : ℕ → Fin k → ℝ) (g : (Fin k → ℝ) → ℝ) : avg ℓ 0 g = g 0 := rfl

theorem avg_succ (ℓ : ℕ → Fin k → ℝ) (t : ℕ) (g : (Fin k → ℝ) → ℝ) : avg ℓ (t + 1) g = avg ℓ t (round (ℓ t) g) := rfl

theorem avg_congr {ℓ ℓ' : ℕ → Fin k → ℝ} {t : ℕ} (h : ∀ s < t, ℓ s = ℓ' s) : avg ℓ t = avg ℓ' t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [avg, avg, ih fun s hs => h s (Nat.lt_succ_of_lt hs), h t (Nat.lt_succ_self t)]

theorem avg_const (ℓ : ℕ → Fin k → ℝ) (t : ℕ) (a : ℝ) : avg ℓ t (fun _ => a) = a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : round (ℓ t) (fun _ => a) = fun _ => a := funext fun L => by
      rw [round_apply, ← sum_mul, sum_weight, one_mul]
    rw [avg_succ, e, ih]

theorem avg_coord (ℓ : ℕ → Fin k → ℝ) (t : ℕ) (i : Fin k) : avg ℓ t (fun L => L i) = ∑ s ∈ range t, ℓ s i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : round (ℓ t) (fun L => L i) = (fun L : Fin k → ℝ => L i) + fun _ => ℓ t i := funext fun L => by
      rw [round_apply]
      simp only [Pi.add_apply, mul_add, sum_add_distrib, sum_weight_one]
      rw [← sum_mul, sum_weight, one_mul]
    rw [avg_succ, e, map_add, ih, avg_const, sum_range_succ]

theorem avg_mono {ℓ : ℕ → Fin k → ℝ} (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (t : ℕ) {g g' : (Fin k → ℝ) → ℝ}
    (h : ∀ L, g L ≤ g' L) : avg ℓ t g ≤ avg ℓ t g' := by
  induction t generalizing g g' with
  | zero => exact h 0
  | succ t ih =>
    refine ih fun L => ?_
    rw [round_apply, round_apply]
    exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h _) (weight_nonneg (hℓ t) A)

/-- The past costs as a sequence, brought into `[0, 1]`. -/
noncomputable def extend {t : ℕ} (past : Fin t → Fin k → ℝ) : ℕ → Fin k → ℝ :=
  fun s i => if h : s < t then max 0 (min 1 (past ⟨s, h⟩ i)) else 0

theorem extend_mem {t : ℕ} (past : Fin t → Fin k → ℝ) (s : ℕ) (i : Fin k) : 0 ≤ extend past s i ∧ extend past s i ≤ 1 := by
  rw [extend]
  split_ifs
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem extend_eq {ℓ : ℕ → Fin k → ℝ} (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) {t s : ℕ} (hs : s < t) :
    extend (fun j : Fin t => ℓ j) s = ℓ s := funext fun i => by
  rw [extend, dite_eq_left hs, min_eq_right (hℓ s i).2, max_eq_right (hℓ s i).1]

/-- Plays `q t L` in the simplex and a potential `F t L` for the costs `1_A` give a learner for the costs in `[0, 1]`. -/
theorem exists_learner [NeZero k] {q : ℕ → (Fin k → ℝ) → Fin k → ℝ} {F : ℕ → (Fin k → ℝ) → ℝ} {κ b : ℕ → ℝ}
    (hq : ∀ t L, q t L ∈ stdSimplex ℝ (Fin k))
    (hstep : ∀ t L A, ∑ i, q t L i * one A i + F (t + 1) (L + one A) ≤ F t L + κ t)
    (hlow : ∀ t L i, -L i - b t ≤ F t L) :
    ∃ p : Learner (Fin k → ℝ) (Fin k → ℝ),
      (∀ (t : ℕ) (past : Fin t → Fin k → ℝ), p t past ∈ stdSimplex ℝ (Fin k)) ∧
      ∀ ℓ : ℕ → Fin k → ℝ, (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) → ∀ T : ℕ,
        expertRegret p ℓ T ≤ F 0 0 + ∑ t ∈ range T, κ t + b T := by
  refine ⟨fun t past i => avg (extend past) t fun L => q t L i, fun t past => ⟨fun i => ?_, ?_⟩, fun ℓ hℓ T => ?_⟩
  · rw [← avg_const (extend past) t 0]
    exact avg_mono (extend_mem past) t fun L => (hq t L).1 i
  · rw [← map_sum]
    have e : ∑ i, (fun L => q t L i) = fun _ => (1 : ℝ) := funext fun L => by
      rw [Finset.sum_apply]
      exact (hq t L).2
    rw [e, avg_const]
  have hplay : ∀ t, avg (extend fun j : Fin t => ℓ j) t = avg ℓ t := fun t => avg_congr fun s hs => extend_eq hℓ hs
  -- one round
  have hround : ∀ t, ∑ i, avg ℓ t (fun L => q t L i) * ℓ t i + avg ℓ (t + 1) (F (t + 1)) ≤ avg ℓ t (F t) + κ t := fun t => by
    have e : ∑ i, avg ℓ t (fun L => q t L i) * ℓ t i = avg ℓ t fun L => ∑ i, q t L i * ℓ t i := by
      have e1 : (fun L => ∑ i, q t L i * ℓ t i) = ∑ i, ℓ t i • fun L => q t L i := funext fun L => by
        rw [Finset.sum_apply]
        exact sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [e, avg_succ, ← map_add, ← avg_const ℓ t (κ t), ← map_add]
    refine avg_mono hℓ t fun L => ?_
    simp only [Pi.add_apply, round_apply]
    have e2 : ∑ i, q t L i * ℓ t i = ∑ A, weight (ℓ t) A * ∑ i, q t L i * one A i := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_weight_one (ℓ t) i, mul_sum]
      exact sum_congr rfl fun A _ => by ring
    rw [e2, ← sum_add_distrib, ← one_mul (F t L + κ t), ← sum_weight (ℓ t), sum_mul]
    refine sum_le_sum fun A _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hstep t L A) (weight_nonneg (hℓ t) A)
  have hsum : ∀ T, ∑ t ∈ range T, ∑ i, avg ℓ t (fun L => q t L i) * ℓ t i + avg ℓ T (F T) ≤ F 0 0 + ∑ t ∈ range T, κ t := by
    intro T
    induction T with
    | zero => simp [avg_zero]
    | succ T ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith [hround T]
  -- the best expert
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => ∑ t ∈ range T, ℓ t i)
  have h1 : -(∑ t ∈ range T, ℓ t i) - b T ≤ avg ℓ T (F T) := by
    have h2 := avg_mono hℓ T fun L => hlow T L i
    have e : (fun L : Fin k → ℝ => -L i - b T) = -(fun L : Fin k → ℝ => L i) - fun _ => b T := rfl
    rwa [e, map_sub, map_neg, avg_coord, avg_const] at h2
  have h3 := hsum T
  rw [expertRegret, ← hi]
  simp only [hplay]
  linarith

end HorizonPrices
