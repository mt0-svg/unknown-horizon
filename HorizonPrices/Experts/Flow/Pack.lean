/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Flow.Check
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Functions on the positions as natural numbers

A function `F` with finite support is the number `val β F = ∑ F i 2^(β i)`. It is linear in `F`. When the values are below `2^β`
they are the digits (`val_digit`), and `val β F` modulo `2^β - 1` is the total mass (`val_mod`). `extract` is the step of the
check that takes half of the mass where a mask allows it. `mask_val` gives the digits of the mask of a class.
-/

open Finset

namespace HorizonPrices.Flow

/-! ## Numbers and functions -/

/-- `∑ F i 2^(β i)` -/
noncomputable def val (β : ℕ) (F : ℕ →₀ ℕ) : ℕ := F.sum fun i a => a * 2 ^ (β * i)

/-- `∑ F i` -/
noncomputable def mass (F : ℕ →₀ ℕ) : ℕ := F.sum fun _ a => a

/-- `∑ F i u i` -/
noncomputable def pair (u : ℕ → ℝ) (F : ℕ →₀ ℕ) : ℝ := F.sum fun i a => (a : ℝ) * u i

variable {β : ℕ} {u : ℕ → ℝ}

@[simp] theorem val_zero : val β 0 = 0 := Finsupp.sum_zero_index
@[simp] theorem mass_zero : mass 0 = 0 := Finsupp.sum_zero_index
@[simp] theorem pair_zero : pair u 0 = 0 := Finsupp.sum_zero_index

theorem val_add (F F' : ℕ →₀ ℕ) : val β (F + F') = val β F + val β F' :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem mass_add (F F' : ℕ →₀ ℕ) : mass (F + F') = mass F + mass F' :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem pair_add (F F' : ℕ →₀ ℕ) : pair u (F + F') = pair u F + pair u F' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

@[simp] theorem val_single (i a : ℕ) : val β (Finsupp.single i a) = a * 2 ^ (β * i) :=
  Finsupp.sum_single_index (zero_mul _)

@[simp] theorem mass_single (i a : ℕ) : mass (Finsupp.single i a) = a := Finsupp.sum_single_index rfl

@[simp] theorem pair_single (i a : ℕ) : pair u (Finsupp.single i a) = a * u i :=
  Finsupp.sum_single_index (by simp)

theorem mass_mapDomain (φ : ℕ → ℕ) (F : ℕ →₀ ℕ) : mass (F.mapDomain φ) = mass F :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

theorem pair_mapDomain (φ : ℕ → ℕ) (F : ℕ →₀ ℕ) : pair u (F.mapDomain φ) = pair (fun i => u (φ i)) F :=
  Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring

/-- The positions moved by `φ`, which is a shift by `s - z` on the support. -/
theorem val_mapDomain {φ : ℕ → ℕ} {F : ℕ →₀ ℕ} {s z : ℕ} (h : ∀ i, F i ≠ 0 → φ i + z = i + s) :
    val β (F.mapDomain φ) * 2 ^ (β * z) = val β F * 2 ^ (β * s) := by
  unfold val
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _, Finsupp.sum, Finsupp.sum, sum_mul,
    sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← mul_add, ← mul_add, h i (Finsupp.mem_support_iff.1 hi)]

theorem le_mass (F : ℕ →₀ ℕ) (i : ℕ) : F i ≤ mass F := by
  by_cases h : i ∈ F.support
  · exact single_le_sum (f := fun i => F i) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.1 h]
    exact Nat.zero_le _

theorem pair_nonneg (hu : ∀ i, 0 ≤ u i) (F : ℕ →₀ ℕ) : 0 ≤ pair u F :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hu i)

theorem mass_eq_pair (F : ℕ →₀ ℕ) : (mass F : ℝ) = pair (fun _ => 1) F := by
  simp [mass, pair, Finsupp.sum]

theorem pair_le {v : ℕ → ℝ} {F : ℕ →₀ ℕ} (h : ∀ i, F i ≠ 0 → u i ≤ v i) : pair u F ≤ pair v F :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (Finsupp.mem_support_iff.1 hi)) (Nat.cast_nonneg _)

/-! ## Digits -/

theorem sum_digits_lt {F : ℕ → ℕ} (hF : ∀ i, F i < 2 ^ β) (n : ℕ) : ∑ i ∈ range n, F i * 2 ^ (β * i) < 2 ^ (β * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, mul_one, pow_add]
    have h1 := Nat.mul_le_mul_right (2 ^ (β * n)) (Nat.succ_le_of_lt (hF n))
    rw [Nat.succ_mul] at h1
    rw [mul_comm (2 ^ (β * n))]
    omega

theorem sum_digits_split {F : ℕ → ℕ} (j n : ℕ) (h : j < n) :
    ∃ q, ∑ i ∈ range n, F i * 2 ^ (β * i) = ∑ i ∈ range j, F i * 2 ^ (β * i) + 2 ^ (β * j) * (F j + 2 ^ β * q) := by
  induction n, Nat.succ_le_of_lt h using Nat.le_induction with
  | base =>
    refine ⟨0, ?_⟩
    rw [sum_range_succ]
    ring
  | succ n hn ih =>
    obtain ⟨q, hq⟩ := ih (Nat.lt_of_succ_le hn)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨q + F (j.succ + d) * 2 ^ (β * d), ?_⟩
    rw [sum_range_succ, hq]
    have : β * (j.succ + d) = β * j + (β + β * d) := by rw [Nat.succ_eq_add_one]; ring
    rw [this, pow_add, pow_add]
    ring

/-- Values below `2^β` are the digits. -/
theorem val_digit {F : ℕ →₀ ℕ} (hF : ∀ i, F i < 2 ^ β) (j : ℕ) : val β F / 2 ^ (β * j) % 2 ^ β = F j := by
  obtain ⟨n, hn⟩ : ∃ n, F.support ⊆ range n := F.support.exists_nat_subset_range
  have h1 : val β F = ∑ i ∈ range (max n (j + 1)), F i * 2 ^ (β * i) :=
    Finsupp.sum_of_support_subset F (hn.trans (range_mono (le_max_left _ _))) _ fun _ _ => zero_mul _
  obtain ⟨q, hq⟩ := sum_digits_split (β := β) (F := F) j (max n (j + 1)) (lt_max_of_lt_right (Nat.lt_succ_self j))
  rw [h1, hq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (sum_digits_lt hF j), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hF j)]

theorem val_modEq (F : ℕ →₀ ℕ) : val β F ≡ mass F [MOD 2 ^ β - 1] := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Nat.ModEq]
  | add F F' h h' =>
    rw [val_add, mass_add]
    exact h.add h'
  | single i a =>
    rw [val_single, mass_single]
    have h1 : 2 ^ β ≡ 1 [MOD 2 ^ β - 1] :=
      ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm
    have h2 := (h1.pow i).mul_left a
    rwa [one_pow, mul_one, ← pow_mul] at h2

/-- The total mass, when it is small. -/
theorem val_mod {F : ℕ →₀ ℕ} (hF : mass F < 2 ^ β - 1) : val β F % (2 ^ β - 1) = mass F := by
  rw [val_modEq F, Nat.mod_eq_of_lt hF]

theorem sum_digits (x n : ℕ) : ∑ i ∈ range n, x / 2 ^ (β * i) % 2 ^ β * 2 ^ (β * i) = x % 2 ^ (β * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, mul_add, mul_one, pow_add, Nat.mod_mul]
    ring

theorem digit_and (x y i : ℕ) :
    (x &&& y) / 2 ^ (β * i) % 2 ^ β = x / 2 ^ (β * i) % 2 ^ β &&& y / 2 ^ (β * i) % 2 ^ β := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow]

/-- **Half of the mass where the mask allows it.** For any `R`, the number `X = (rest >>> 1) &&& R &&& m` is a function `h` with
`2 h ≤ F`, where `rest = val β F`, and `h` lives where the digits of the mask `m` are not `0`. -/
theorem extract (hβ : 1 ≤ β) {F : ℕ →₀ ℕ} (hF : ∀ i, F i < 2 ^ β) (R : ℕ) {m : ℕ}
    (hm : ∀ i, m / 2 ^ (β * i) % 2 ^ β < 2 ^ (β - 1)) :
    ∃ h : ℕ →₀ ℕ, (val β F >>> 1 &&& R) &&& m = val β h ∧ (∀ i, 2 * h i ≤ F i) ∧
      ∀ i, h i ≠ 0 → m / 2 ^ (β * i) % 2 ^ β ≠ 0 := by
  set X := (val β F >>> 1 &&& R) &&& m with hX
  have hlt : ∀ i, X < i → X / 2 ^ (β * i) % 2 ^ β = 0 := fun i hi => by
    rw [Nat.div_eq_of_lt, Nat.zero_mod]
    calc X < i := hi
      _ < 2 ^ i := Nat.lt_two_pow_self
      _ ≤ 2 ^ (β * i) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left i hβ)
  refine ⟨Finsupp.onFinset (range (X + 1)) (fun i => X / 2 ^ (β * i) % 2 ^ β) fun i hi => ?_, ?_, fun i => ?_, fun i hi => ?_⟩
  · by_contra h
    exact hi (hlt i (by rw [mem_range] at h; omega))
  · rw [val, Finsupp.onFinset_sum _ fun _ => zero_mul _, sum_digits, Nat.mod_eq_of_lt]
    calc X < X + 1 := Nat.lt_succ_self X
      _ < 2 ^ (X + 1) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (β * (X + 1)) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hβ)
  · rw [Finsupp.onFinset_apply, ← val_digit hF i, hX, digit_and, digit_and]
    set y := val β F / 2 ^ (β * i) with hy
    have h1 : val β F >>> 1 / 2 ^ (β * i) = y / 2 := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    have h2 : 2 ^ β = 2 * 2 ^ (β - 1) := by rw [← pow_succ', Nat.sub_add_cancel hβ]
    have h3 : (y / 2 % 2 ^ β &&& R / 2 ^ (β * i) % 2 ^ β) &&& m / 2 ^ (β * i) % 2 ^ β ≤ y / 2 % 2 ^ (β - 1) := by
      have h4 : m / 2 ^ (β * i) % 2 ^ β = m / 2 ^ (β * i) % 2 ^ β % 2 ^ (β - 1) := (Nat.mod_eq_of_lt (hm i)).symm
      have h5 : ∀ a r t : ℕ, (a &&& r) &&& t % 2 ^ (β - 1) ≤ a % 2 ^ (β - 1) := fun a r t => by
        have h6 : (a &&& r) &&& t % 2 ^ (β - 1) = (a % 2 ^ (β - 1) &&& r % 2 ^ (β - 1)) &&& t % 2 ^ (β - 1) := by
          rw [← Nat.and_mod_two_pow, ← Nat.and_mod_two_pow]
          refine Nat.eq_of_testBit_eq fun q => ?_
          simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
          cases decide (q < β - 1) <;> simp
        rw [h6]
        exact Nat.and_le_left.trans Nat.and_le_left
      rw [h4]
      refine (h5 _ _ _).trans (le_of_eq ?_)
      exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.sub_le _ _))
    rw [h1]
    have h4 : y / 2 % 2 ^ (β - 1) = y % 2 ^ β / 2 := by rw [h2, Nat.mod_mul_right_div_self]
    rw [h4] at h3
    omega
  · rw [Finsupp.onFinset_apply, hX, digit_and] at hi
    intro h0
    rw [h0, Nat.and_zero] at hi
    exact hi rfl

/-! ## Positions -/

/-- The gaps of a state are below the bases. -/
def Bd (M g : List ℕ) : Prop := List.Forall₂ (fun m x => x < m) M g

/-- The gaps at a position. -/
def unpos : List ℕ → ℕ → List ℕ
  | [], _ => []
  | m :: M, i => i % m :: unpos M (i / m)

theorem unpos_pos {M g : List ℕ} (h : Bd M g) : unpos M (pos M g) = g := by
  induction h with
  | nil => rfl
  | @cons m x M g hx _ ih =>
    rw [pos, unpos, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx),
      Nat.div_eq_of_lt hx, zero_add, ih]

/-- The gaps are in the ranges. -/
def InR (R : List (ℕ × ℕ)) (g : List ℕ) : Prop := List.Forall₂ (fun p x => p.1 ≤ x ∧ x < p.1 + p.2) R g

/-- One gap of a mask. -/
theorem maskSum_val {x e m lo n : ℕ} (hm : lo + n ≤ m) (he : 0 < e) {Q : ℕ → Prop} {F' : ℕ →₀ ℕ}
    (h1 : ∀ i, F' i ≤ x) (h2 : ∀ i, F' i ≠ 0 → ∃ p, Q p ∧ i = e * m * p) :
    ∃ F : ℕ →₀ ℕ, maskSum (β * e) (val β F') lo n = val β F ∧ (∀ i, F i ≤ x) ∧
      ∀ i, F i ≠ 0 → ∃ a p, lo ≤ a ∧ a < lo + n ∧ Q p ∧ i = e * (a + m * p) := by
  induction n with
  | zero => exact ⟨0, by simp [maskSum], fun i => by simp, fun i hi => absurd rfl hi⟩
  | succ n ih =>
    obtain ⟨F, e1, e2, e3⟩ := ih (by omega)
    have hinj : Function.Injective fun i => i + e * (lo + n) := add_left_injective _
    have hsh : ∀ i, (F'.mapDomain fun i => i + e * (lo + n)) i ≠ 0 →
        ∃ p, Q p ∧ i = e * (lo + n + m * p) ∧ (F'.mapDomain fun i => i + e * (lo + n)) i ≤ x := fun i hi => by
      have h3 : i ∈ Set.range fun i => i + e * (lo + n) := by
        by_contra h
        exact hi (Finsupp.mapDomain_of_notMem_range _ _ h)
      obtain ⟨i', rfl⟩ := h3
      have h5 : (F'.mapDomain fun i => i + e * (lo + n)) (i' + e * (lo + n)) = F' i' := Finsupp.mapDomain_apply_of_injective hinj F' i'
      simp only at hi ⊢
      rw [h5] at hi ⊢
      obtain ⟨p, hp, rfl⟩ := h2 i' hi
      exact ⟨p, hp, by ring, h1 _⟩
    refine ⟨F + F'.mapDomain fun i => i + e * (lo + n), ?_, fun i => ?_, fun i hi => ?_⟩
    · have h3 := val_mapDomain (β := β) (φ := fun i => i + e * (lo + n)) (F := F') (s := e * (lo + n)) (z := 0)
        fun i _ => rfl
      rw [mul_zero, pow_zero, mul_one] at h3
      rw [maskSum, e1, val_add, h3, Nat.shiftLeft_eq, mul_assoc]
    · rw [Finsupp.add_apply]
      by_cases h3 : F i = 0
      · rw [h3, zero_add]
        by_cases h4 : (F'.mapDomain fun i => i + e * (lo + n)) i = 0
        · rw [h4]
          exact Nat.zero_le x
        · exact (hsh i h4).choose_spec.2.2
      · by_cases h4 : (F'.mapDomain fun i => i + e * (lo + n)) i = 0
        · rw [h4, add_zero]
          exact e2 i
        · obtain ⟨a, p, ha, ha', -, h5⟩ := e3 i h3
          obtain ⟨p', -, h6, -⟩ := hsh i h4
          have h7 := Nat.eq_of_mul_eq_mul_left he (h5.symm.trans h6)
          have h8 := congrArg (· % m) h7
          simp only [Nat.add_mul_mod_self_left] at h8
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h8
          omega
    · rw [Finsupp.add_apply] at hi
      by_cases h3 : F i = 0
      · rw [h3, zero_add] at hi
        obtain ⟨p, hp, h5, -⟩ := hsh i hi
        exact ⟨lo + n, p, by omega, by omega, hp, h5⟩
      · obtain ⟨a, p, ha, ha', hp, h5⟩ := e3 i h3
        exact ⟨a, p, ha, by omega, hp, h5⟩

/-- **The digits of a mask**: at most `x`, and `0` at every position that is not the one of a state in the ranges. -/
theorem mask_val {x : ℕ} {R : List (ℕ × ℕ)} {M : List ℕ} (h : List.Forall₂ (fun (p : ℕ × ℕ) m => p.1 + p.2 ≤ m) R M)
    {e : ℕ} (he : 0 < e) (hM : ∀ m ∈ M, 0 < m) :
    ∃ F : ℕ →₀ ℕ, mask x R M (β * e) = val β F ∧ (∀ i, F i ≤ x) ∧
      ∀ i, F i ≠ 0 → ∃ g, InR R g ∧ i = e * pos M g := by
  induction h generalizing e with
  | nil =>
    refine ⟨Finsupp.single 0 x, by simp [mask], fun i => ?_, fun i hi => ⟨[], .nil, ?_⟩⟩
    · rw [Finsupp.single_apply]
      split_ifs <;> simp
    · rw [Finsupp.single_apply] at hi
      simp only [pos, mul_zero]
      by_contra h
      simp [Ne.symm h] at hi
  | @cons p m R M hp _ ih =>
    have hm : 0 < m := hM m (by simp)
    obtain ⟨F', h1, h2, h3⟩ := ih (Nat.mul_pos he hm) fun m' hm' => hM m' (by simp [hm'])
    obtain ⟨F, e1, e2, e3⟩ := maskSum_val (β := β) hp he (Q := fun q => ∃ g, InR R g ∧ q = pos M g) h2 fun i hi => by
      obtain ⟨g, hg, h4⟩ := h3 i hi
      exact ⟨_, ⟨g, hg, rfl⟩, h4⟩
    refine ⟨F, ?_, e2, fun i hi => ?_⟩
    · rw [← e1, ← h1, mask, mul_assoc]
    · obtain ⟨a, q, ha, ha', ⟨g, hg, rfl⟩, h4⟩ := e3 i hi
      exact ⟨a :: g, .cons ⟨ha, ha'⟩ hg, by rw [pos, h4]⟩

end HorizonPrices.Flow
