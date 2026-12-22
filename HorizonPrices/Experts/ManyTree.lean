/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Price
public import HorizonPrices.Experts.Simplex
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
# Many experts: a tree whose steps are vectors of signs

A walk of `2n` signs ends at `-2j` or below with probability at least `exp(-j²/(n - j)) / (2n)`, by one binomial
coefficient (`choose_div_ge`, `choose_le_low`). For `k` independent walks the probability that none does is a product
over the experts, and one tree is as good as the mean over the signs (`exists_tree`). This gives a lower bound of the
price of `k` experts for every `n` and `j` (`tree_le_expertPrice`).
-/

-- the other statements on experts use `stdSimplex`, which Mathlib is replacing
set_option linter.deprecated false

open Real Finset UnknownHorizon

namespace HorizonPrices

/-! ## One binomial coefficient -/

theorem choose_ge {n J : ℕ} (hJ : J < n) (j : ℕ) (hj : j ≤ J) :
    (n.centralBinom : ℝ) * exp (-((j : ℝ) ^ 2 / (n - J))) ≤ (2 * n).choose (n + j) := by
  have hJ' : (0 : ℝ) < n - J := sub_pos.2 (by exact_mod_cast hJ)
  induction j with
  | zero => simp [Nat.centralBinom]
  | succ i ih =>
    have h1 := ih (by omega)
    have hi : (i : ℝ) ≤ J := by exact_mod_cast (by omega : i ≤ J)
    have h2 : ((2 * n).choose (n + (i + 1)) : ℝ) * (n + i + 1) = (2 * n).choose (n + i) * (n - i) := by
      have h3 := Nat.choose_succ_right_eq (2 * n) (n + i)
      rw [show 2 * n - (n + i) = n - i by omega] at h3
      rw [← Nat.cast_sub (by omega : i ≤ n), ← add_assoc]
      exact_mod_cast h3
    have h4 : (n + i + 1 : ℝ) ≤ (n - i) * exp ((2 * i + 1) / (n - J)) := by
      have h5 := mul_le_mul_of_nonneg_left (add_one_le_exp ((2 * i + 1 : ℝ) / (n - J))) (by linarith : (0 : ℝ) ≤ n - i)
      have h6 : (2 * i + 1 : ℝ) ≤ (n - i) * ((2 * i + 1) / (n - J)) := by
        rw [mul_div_assoc', le_div_iff₀ hJ', mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h7 : exp (-(((i + 1 : ℕ) : ℝ) ^ 2 / (n - J))) * exp ((2 * i + 1) / (n - J)) = exp (-((i : ℝ) ^ 2 / (n - J))) := by
      rw [← exp_add]
      congr 1
      push_cast
      field_simp
      ring
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < n + i + 1)
    calc (n.centralBinom : ℝ) * exp (-(((i + 1 : ℕ) : ℝ) ^ 2 / (n - J))) * (n + i + 1)
        ≤ n.centralBinom * exp (-(((i + 1 : ℕ) : ℝ) ^ 2 / (n - J))) * ((n - i) * exp ((2 * i + 1) / (n - J))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = n.centralBinom * exp (-((i : ℝ) ^ 2 / (n - J))) * (n - i) := by rw [← h7]; ring
      _ ≤ (2 * n).choose (n + i) * (n - i) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (2 * n).choose (n + (i + 1)) * (n + i + 1) := h2.symm

theorem choose_div_ge {n j : ℕ} (hj : j < n) :
    exp (-((j : ℝ) ^ 2 / (n - j))) / (2 * n) ≤ (2 * n).choose (n + j) / 2 ^ (2 * n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := choose_ge hj j le_rfl
  have h2 : (2 : ℝ) ^ (2 * n) ≤ 2 * n * n.centralBinom := by
    rw [pow_mul]
    norm_num
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom n (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc exp (-((j : ℝ) ^ 2 / (n - j))) * 2 ^ (2 * n) ≤ exp (-((j : ℝ) ^ 2 / (n - j))) * (2 * n * n.centralBinom) :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = n.centralBinom * exp (-((j : ℝ) ^ 2 / (n - j))) * (2 * n) := by ring
    _ ≤ (2 * n).choose (n + j) * (2 * n) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ## One expert -/

/-- The probability that a walk of `t` signs started at `s` ends at `-a` or below. -/
noncomputable def low (a : ℝ) : ℕ → ℝ → ℝ
  | 0, s => if s ≤ -a then 1 else 0
  | t + 1, s => (low a t (s + 1) + low a t (s - 1)) / 2

theorem low_mem (a : ℝ) (t : ℕ) (s : ℝ) : 0 ≤ low a t s ∧ low a t s ≤ 1 := by
  induction t generalizing s with
  | zero => simp only [low]; split_ifs <;> norm_num
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (s + 1)
    obtain ⟨h3, h4⟩ := ih (s - 1)
    simp only [low]
    constructor <;> linarith

theorem choose_le_low (a : ℝ) (t i : ℕ) (s : ℝ) (h : s + t - 2 * i ≤ -a) :
    (t.choose i : ℝ) / 2 ^ t ≤ low a t s := by
  induction t generalizing s i with
  | zero =>
    cases i with
    | zero =>
      have h1 : s ≤ -a := by simpa using h
      simp [low, h1]
    | succ i => simpa using (low_mem a 0 s).1
  | succ t ih =>
    push_cast at h
    have h1 := ih i (s + 1) (by linarith)
    cases i with
    | zero =>
      have h2 := (low_mem a t (s - 1)).1
      simp only [Nat.choose_zero_right, Nat.cast_one, low, pow_succ, div_mul_eq_div_div] at h1 ⊢
      linarith
    | succ i =>
      have h2 := ih i (s - 1) (by push_cast at h; linarith)
      rw [Nat.choose_succ_succ, low, pow_succ, Nat.cast_add, div_mul_eq_div_div, add_div]
      linarith

/-! ## The tree -/

variable {k : ℕ}

/-- A vector of signs. -/
noncomputable def signs (e : Fin k → Bool) : Fin k → ℝ := fun i => if e i then 1 else -1

theorem sum_signs_add (f : ℝ → ℝ) (S : Fin k → ℝ) :
    ∑ e : Fin k → Bool, ∏ i, f ((S + signs e) i) = ∏ i, (f (S i + 1) + f (S i - 1)) := by
  have h := Fintype.prod_sum fun (i : Fin k) (b : Bool) => f (S i + if b then 1 else -1)
  simpa [sub_eq_add_neg, signs] using h.symm

theorem sum_signs_sub (f : ℝ → ℝ) (S : Fin k → ℝ) :
    ∑ e : Fin k → Bool, ∏ i, f ((S - signs e) i) = ∏ i, (f (S i + 1) + f (S i - 1)) := by
  have h := Fintype.prod_sum fun (i : Fin k) (b : Bool) => f (S i - if b then 1 else -1)
  simpa [sub_eq_add_neg, signs, add_comm] using h.symm

/-- Some vector of signs is as good as the mean over all of them. -/
theorem exists_signs (a : ℝ) (t : ℕ) (S : Fin k → ℝ) : ∃ e : Fin k → Bool,
    ∏ i, (1 - low a t ((S + signs e) i)) + ∏ i, (1 - low a t ((S - signs e) i)) ≤ 2 * ∏ i, (1 - low a (t + 1) (S i)) := by
  have h1 : ∏ i, (1 - low a t (S i + 1) + (1 - low a t (S i - 1))) = 2 ^ k * ∏ i, (1 - low a (t + 1) (S i)) := by
    have h2 : (2 : ℝ) ^ k = ∏ _i : Fin k, 2 := by simp
    rw [h2, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [low]; ring
  obtain ⟨e, -, he⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin k → Bool))) univ_nonempty
    (f := fun e => ∏ i, (1 - low a t ((S + signs e) i)) + ∏ i, (1 - low a t ((S - signs e) i)))
    (g := fun _ => 2 * ∏ i, (1 - low a (t + 1) (S i))) (by
      rw [sum_add_distrib, sum_signs_add fun s => 1 - low a t s, sum_signs_sub fun s => 1 - low a t s, h1, sum_const,
        card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_of_eq (by ring))
  exact ⟨e, he⟩

section

variable [NeZero k]

theorem signs_bounds (e : Fin k → Bool) :
    |(∑ i, signs e i) / k| ≤ 1 ∧ 0 ≤ expRange k (signs e) ∧ expRange k (signs e) ≤ 1 := by
  have h0 : ∀ i, |signs e i| ≤ 1 := fun i => by
    unfold signs
    split_ifs <;> simp
  have hk := k_pos (k := k)
  have h1 := gain_experts.pair (signs e)
  have h2 := gain_experts.nonneg (signs e)
  have h3 := gain_experts.nonneg (-signs e)
  have h4 : -1 ≤ ⨅ i, signs e i := le_ciInf fun i => (abs_le.1 (h0 i)).1
  have h5 : -1 ≤ ⨅ i, (-signs e) i := le_ciInf fun i => by
    rw [Pi.neg_apply]
    linarith [(abs_le.1 (h0 i)).2]
  refine ⟨?_, by linarith, ?_⟩
  · rw [abs_div, abs_of_pos hk, div_le_one hk]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h0 i).trans (le_of_eq ?_))
    simp
  · rw [expGain_eq, expGain_eq] at h1
    simp only [Pi.neg_apply, sum_neg_distrib, neg_div] at h1 h5
    linarith

/-- The tree of signs with `t` levels from `S`. -/
theorem exists_tree {a b : ℝ} (hab : 0 ≤ a + b) (t : ℕ) (S : Fin k → ℝ) (V : ℝ) (hS : (∑ i, S i) / k + t ≤ b) :
    ∃ T : FairTree (Fin k → ℝ),
      (∑ i, S i) / k + a - (a + b) * ∏ i, (1 - low a t (S i)) ≤ T.mean (expRange k) (fun Z _ => expGain k Z) S V ∧
      T.mean (expRange k) (fun _ τ => √τ) S V ≤ √(V + t) := by
  induction t generalizing S V with
  | zero =>
    refine ⟨.leaf, ?_, by simp⟩
    rw [FairTree.mean_leaf]
    by_cases h : ∃ i, S i ≤ -a
    · obtain ⟨i, hi⟩ := h
      have h1 : ∏ i, (1 - low a 0 (S i)) = 0 := prod_eq_zero (mem_univ i) (by simp [low, hi])
      have h2 := ciInf_le (Set.finite_range S).bddBelow i
      rw [h1, expGain_eq]
      linarith
    · have h1 : ∏ i, (1 - low a 0 (S i)) = 1 := prod_eq_one fun i _ => by
        have h2 : ¬S i ≤ -a := fun h3 => h ⟨i, h3⟩
        simp [low, h2]
      have h2 := gain_experts.nonneg S
      rw [h1]
      push_cast at hS
      linarith
  | succ t ih =>
    obtain ⟨e, he⟩ := exists_signs a t S
    obtain ⟨h1, h2, h3⟩ := signs_bounds e
    obtain ⟨h4, h5⟩ := abs_le.1 h1
    push_cast at hS
    have h6 : (∑ i, (S + signs e) i) / k = (∑ i, S i) / k + (∑ i, signs e i) / k := by
      simp only [Pi.add_apply, sum_add_distrib, add_div]
    have h7 : (∑ i, (S - signs e) i) / k = (∑ i, S i) / k - (∑ i, signs e i) / k := by
      simp only [Pi.sub_apply, sum_sub_distrib, sub_div]
    obtain ⟨p, hp1, hp2⟩ := ih (S + signs e) (V + expRange k (signs e) ^ 2) (by linarith)
    obtain ⟨q, hq1, hq2⟩ := ih (S - signs e) (V + expRange k (signs e) ^ 2) (by linarith)
    have h8 := mul_le_mul_of_nonneg_left he hab
    have h9 : √(V + expRange k (signs e) ^ 2 + t) ≤ √(V + (t + 1 : ℕ)) :=
      sqrt_le_sqrt (by push_cast; linarith [pow_le_one₀ (n := 2) h2 h3])
    refine ⟨.node (signs e) p q, ?_, ?_⟩
    · rw [FairTree.mean_node]
      linarith
    · rw [FairTree.mean_node]
      linarith

end

/-- **Many experts, lower bound with two free integers.** -/
theorem tree_le_expertPrice {n j : ℕ} (hk : 2 ≤ k) (hjn : j < n) :
    ((((j : ℝ) - 4 * n ^ 2 / k * exp ((j : ℝ) ^ 2 / (n - j))) / √(2 * n) : ℝ) : EReal) ≤ expertPrice k := by
  have : NeZero k := ⟨by omega⟩
  have hk0 := k_pos (k := k)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn.le
  have hr : 0 < √(2 * n : ℝ) := sqrt_pos.2 (by positivity)
  set E := exp ((j : ℝ) ^ 2 / (n - j)) with hE
  have hE0 : 0 < E := exp_pos _
  rcases le_or_gt (((j : ℝ) - 4 * n ^ 2 / k * E) / √(2 * n)) 0 with h0 | h0
  · refine le_trans (EReal.coe_le_coe_iff.2 (h0.trans ?_)) (expertPrice_bounds hk).1
    have h1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (mul_nonneg gamma_pos.le (by linarith)) hk0.le
  refine le_expertPrice_of_trees hk h0 fun C hC hT => ?_
  obtain ⟨T, h1, h2⟩ := exists_tree (k := k) (a := 2 * j) (b := 2 * n) (by positivity) (2 * n) 0 0 (by simp)
  have h3 := hT T
  set q := low (2 * j) (2 * n) 0 with hq
  have h4 : ∏ i : Fin k, (1 - low (2 * j) (2 * n) ((0 : Fin k → ℝ) i)) = (1 - q) ^ k := by simp [hq]
  have h5 : 1 / (2 * n * E) ≤ q := by
    refine le_trans (le_of_eq ?_) ((choose_div_ge hjn).trans (choose_le_low (2 * j) (2 * n) (n + j) 0 ?_))
    · rw [exp_neg, ← hE]
      field_simp
    · push_cast
      linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) h5
  have h6 : (1 - q) ^ k ≤ 2 * n * E / k := by
    have h7 : (1 - q) ^ k ≤ exp (-(k * q)) := by
      have h8 := pow_le_pow_left₀ (by linarith [(low_mem (2 * j) (2 * n) 0).2]) (one_sub_le_exp_neg q) k
      rwa [← exp_nat_mul, mul_neg] at h8
    have h8 : exp (-(k * q)) ≤ 1 / (k * q) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (k * q)])
    refine h7.trans (h8.trans ?_)
    rw [div_le_div_iff₀ (by positivity) hk0]
    have h9 := (div_le_iff₀ (by positivity)).1 h5
    nlinarith
  have h7 : (2 * j + 2 * n : ℝ) * (1 - q) ^ k ≤ 4 * n * (2 * n * E / k) :=
    mul_le_mul (by linarith) h6 (pow_nonneg (by linarith [(low_mem (2 * j) (2 * n) 0).2]) k) (by positivity)
  rw [h4] at h1
  simp only [Pi.zero_apply, sum_const_zero, zero_div, zero_add] at h1 h2
  have h8 := h3.trans (mul_le_mul_of_nonneg_left h2 hC)
  push_cast at h8
  rw [mul_div_assoc', div_le_iff₀ hr]
  have h9 : 4 * n * (2 * n * E / k) = 2 * (4 * n ^ 2 / k * E) := by ring
  linarith

end HorizonPrices
