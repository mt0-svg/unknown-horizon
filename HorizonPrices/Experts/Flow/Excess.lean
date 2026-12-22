/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Simplex
public import HorizonPrices.Experts.Flow.Check
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# The value of the trees above the value of stopping

For a state `g`, the list of the gaps of `k` integers `s` in decreasing order, and
`S = -2 s`, let `U(g, w) = V(S, w) - H(S) + C √w`: what the value `V` of the trees has above the tree with one leaf. The three
properties here are all that the soundness of the check uses of the game.
-/

open Real UnknownHorizon

namespace HorizonPrices.Flow

/-- The integers with the gaps `g`, the last one `0`: `s_i = ∑_{r ≥ i} g_r`. -/
noncomputable def vec (k : ℕ) (g : List ℕ) : Fin k → ℝ := fun i => ((g.drop i).sum : ℕ)

/-- `U(g, w) = V(-2 s, w) - H(-2 s) + C √w`. -/
noncomputable def excess (C : ℝ) (k : ℕ) (g : List ℕ) (w : ℝ) : ℝ :=
  homValue (expGain k) (expRange k) C (fun i => -2 * vec k g i) w - expGain k (fun i => -2 * vec k g i) + C * √w

/-! ## Lists of gaps and lists of places -/

theorem sum_drop (g : List ℕ) (r : ℕ) : (g.drop r).sum = g.getD r 0 + (g.drop (r + 1)).sum := by
  induction g generalizing r with
  | nil => simp
  | cons x g ih =>
    cases r with
    | zero => simp
    | succ r => simpa using ih r

theorem sum_drop_le (g : List ℕ) (r : ℕ) : (g.drop r).sum ≤ g.sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_drop g r] at ih
    omega

theorem sum_double (g : List ℕ) : (g.map (2 * ·)).sum = 2 * g.sum := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
    ring

/-- The sums of the gaps of a child: `s + 1_A`, less its last entry. -/
theorem child_sum (A : List Bool) (g : List ℕ) (hA : A.length = g.length + 1)
    (hd : ∀ r, A.getD r false = false → A.getD (r + 1) false = true → 1 ≤ g.getD r 0) (i : ℕ) (hi : i ≤ g.length) :
    ((child A g).drop i).sum + (A.getD g.length false).toNat = (g.drop i).sum + (A.getD i false).toNat := by
  induction g generalizing A i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    match A, hA with
    | [a], _ => simp [child]
  | cons x g ih =>
    match A, hA with
    | a :: b :: A, hA =>
      have hd' : ∀ r, (b :: A).getD r false = false → (b :: A).getD (r + 1) false = true → 1 ≤ g.getD r 0 := fun r => hd (r + 1)
      have hA' : (b :: A).length = g.length + 1 := Nat.succ.inj hA
      have h0 : b.toNat ≤ x + a.toNat := by
        have h : a = false → b = true → 1 ≤ x := hd 0
        cases b with
        | false => exact Nat.zero_le _
        | true =>
          cases a with
          | false => exact h rfl rfl
          | true => exact Nat.le_add_left _ _
      cases i with
      | zero =>
        have h1 := ih (b :: A) hA' hd' 0 (Nat.zero_le _)
        simp only [child, List.drop_zero, List.sum_cons, List.length_cons, List.getD_cons_succ, List.getD_cons_zero] at h1 ⊢
        omega
      | succ i =>
        have h1 := ih (b :: A) hA' hd' i (Nat.le_of_succ_le_succ hi)
        simp only [child, List.drop_succ_cons, List.length_cons, List.getD_cons_succ] at h1 ⊢
        exact h1

theorem length_swapAt (r : ℕ) (l : List Bool) : (swapAt r l).length = l.length := by
  induction r generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl
  | succ r ih =>
    match l with
    | [] => rfl
    | a :: l => simp [swapAt, ih]

theorem swapAt_of_le {r : ℕ} {l : List Bool} (h : l.length ≤ r + 1) : swapAt r l = l := by
  induction r generalizing l with
  | zero =>
    match l, h with
    | [], _ => rfl
    | [_], _ => rfl
  | succ r ih =>
    match l, h with
    | [], _ => rfl
    | a :: l, h => rw [swapAt, ih (Nat.le_of_succ_le_succ h)]

theorem getD_swapAt {r : ℕ} {l : List Bool} (h : r + 1 < l.length) (n : ℕ) :
    (swapAt r l).getD n false = l.getD (if n = r then r + 1 else if n = r + 1 then r else n) false := by
  induction r generalizing l n with
  | zero =>
    match l, h with
    | a :: b :: l, _ =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | n + 2 => simp [swapAt]
  | succ r ih =>
    match l, h with
    | a :: l, h =>
      match n with
      | 0 => simp [swapAt]
      | n + 1 =>
        simp only [swapAt, List.getD_cons_succ, ih (Nat.lt_of_succ_lt_succ h), add_left_inj]
        split_ifs <;> rfl

/-- Exchanges across gaps equal to `0` are a permutation of the places that fixes the integers. -/
theorem exists_perm {k : ℕ} (g : List ℕ) (sw : List ℕ) (hsw : ∀ r ∈ sw, g.getD r 0 = 0) (l : List Bool) (hl : l.length = k) :
    (sw.foldl (fun l r => swapAt r l) l).length = k ∧
      ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k,
        (sw.foldl (fun l r => swapAt r l) l).getD i false = l.getD (σ i) false ∧ vec k g (σ i) = vec k g i := by
  induction sw generalizing l with
  | nil => exact ⟨hl, 1, fun i => ⟨rfl, rfl⟩⟩
  | cons r sw ih =>
    obtain ⟨h1, σ, hσ⟩ := ih (fun r hr => hsw r (List.mem_cons_of_mem _ hr)) (swapAt r l) ((length_swapAt r l).trans hl)
    refine ⟨h1, ?_⟩
    by_cases hr : r + 1 < k
    · let τ : Equiv.Perm (Fin k) := Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩
      have hτ : ∀ i : Fin k, ((τ i : Fin k) : ℕ) = if (i : ℕ) = r then r + 1 else if (i : ℕ) = r + 1 then r else i := fun i => by
        simp only [τ, Equiv.swap_apply_def, Fin.ext_iff]
        split_ifs <;> rfl
      have hv : ∀ i, vec k g (τ i) = vec k g i := fun i => by
        have h2 : (g.drop r).sum = (g.drop (r + 1)).sum := by rw [sum_drop, hsw r List.mem_cons_self, zero_add]
        simp only [vec, hτ]
        split_ifs with h3 h4
        · rw [h3, h2]
        · rw [h4, h2]
        · rfl
      refine ⟨σ.trans τ, fun i => ⟨?_, ?_⟩⟩
      · rw [List.foldl_cons, (hσ i).1, getD_swapAt (by omega), Equiv.trans_apply, hτ]
      · rw [Equiv.trans_apply, hv]
        exact (hσ i).2
    · refine ⟨σ, fun i => ⟨?_, (hσ i).2⟩⟩
      rw [List.foldl_cons, (hσ i).1, swapAt_of_le (by omega)]

/-- `1` at the places of `A`, `0` at the others. -/
noncomputable def ind (k : ℕ) (A : List Bool) : Fin k → ℝ := fun i => ((A.getD i false).toNat : ℝ)

theorem ind_mem (k : ℕ) (A : List Bool) (i : Fin k) : 0 ≤ ind k A i ∧ ind k A i ≤ 1 := by
  rw [ind]
  cases A.getD i false <;> norm_num

theorem ind_not {k : ℕ} {A : List Bool} (hA : A.length = k) (i : Fin k) :
    (((A.map not).getD i false).toNat : ℝ) = 1 - ind k A i := by
  have h1 : (i : ℕ) < A.length := hA ▸ i.2
  have h2 : (i : ℕ) < (A.map not).length := by rwa [List.length_map]
  rw [ind, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h1, List.getElem_map]
  cases A[(i : ℕ)] <;> norm_num

theorem vec_child {k : ℕ} {A : List Bool} {g : List ℕ} (hA : A.length = k) (hg : g.length + 1 = k)
    (hd : ∀ r, A.getD r false = false → A.getD (r + 1) false = true → 1 ≤ g.getD r 0) (i : Fin k) :
    vec k (child A g) i = vec k g i + ind k A i + -((A.getD g.length false).toNat : ℝ) := by
  have h : ((((child A g).drop i).sum + (A.getD g.length false).toNat : ℕ) : ℝ)
      = (((g.drop i).sum + (A.getD i false).toNat : ℕ) : ℝ) :=
    congrArg _ (child_sum A g (by omega) hd i (by omega))
  rw [Nat.cast_add, Nat.cast_add] at h
  simp only [vec, ind]
  linarith

theorem headD_eq (l : List Bool) : l.headD false = l.getD 0 false := by cases l <;> rfl

/-! ## The value at real numbers -/

variable {k : ℕ} [NeZero k] {C : ℝ}

/-- `U(s, w)` for real numbers `s`. -/
noncomputable def excessR (C : ℝ) (s : Fin k → ℝ) (w : ℝ) : ℝ :=
  homValue (expGain k) (expRange k) C (fun i => -2 * s i) w - expGain k (fun i => -2 * s i) + C * √w

theorem expRange_le_one {S : Fin k → ℝ} (h : ∀ i, -1 ≤ S i ∧ S i ≤ 1) : expRange k S ≤ 1 := by
  have h1 := gain_experts.pair S
  have h2 : -1 ≤ ⨅ i, S i := le_ciInf fun i => (h i).1
  have h3 : -1 ≤ ⨅ i, (-S) i := le_ciInf fun i => neg_le_neg (h i).2
  rw [expGain_eq, expGain_eq] at h1
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_div] at h1 h3
  linarith

theorem expGain_le_of_const {S S' : Fin k → ℝ} (a : ℝ) (h : ∀ i, S i - S' i = a) : expGain k S ≤ expGain k S' := by
  have h1 := gain_experts.le_add_sub S S'
  rwa [show S - S' = fun _ => a from funext h, expGain_const, add_zero] at h1

variable (hC : 0 ≤ C) (hT : TreeBound (expGain k) (expRange k) C)
include hC hT

theorem excessR_const {s s' : Fin k → ℝ} (a : ℝ) (h : ∀ i, s' i = s i + a) {w : ℝ} (hw : 0 ≤ w) :
    excessR C s' w = excessR C s w := by
  have e1 : ∀ i, -2 * s' i - -2 * s i = -2 * a := fun i => by rw [h]; ring
  have e2 : ∀ i, -2 * s i - -2 * s' i = 2 * a := fun i => by rw [h]; ring
  rw [excessR, excessR, le_antisymm (value_le_of_const hC hT _ e1 hw) (value_le_of_const hC hT _ e2 hw),
    le_antisymm (expGain_le_of_const _ e1) (expGain_le_of_const _ e2)]

theorem excessR_perm (σ : Equiv.Perm (Fin k)) (s : Fin k → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    excessR C (fun i => s (σ i)) w = excessR C s w := by
  have h1 := value_perm_le hC hT σ (fun i => -2 * s i) hw
  have h2 := value_perm_le hC hT σ.symm (fun i => -2 * s (σ i)) hw
  simp only [Equiv.apply_symm_apply] at h2
  rw [excessR, excessR, le_antisymm h1 h2, expGain_perm σ fun i => -2 * s i]

/-- One step `± (2 a - 1)`, for `a` with values in `[0, 1]`. The two places `i` and `j` are leaders. -/
theorem excessR_step (s a : Fin k → ℝ) (ha : ∀ l, 0 ≤ a l ∧ a l ≤ 1) {i j : Fin k} (hi : ∀ l, s l ≤ s i) (hj : s j = s i)
    {w : ℝ} (hw : 0 ≤ w) :
    (excessR C (fun l => s l + a l) (w + 1) + excessR C (fun l => s l + (1 - a l)) (w + 1)) / 2 + (a i - a j)
      - C * (√(w + 1) - √w) ≤ excessR C s w := by
  set S : Fin k → ℝ := fun l => -2 * s l with hS
  set y : Fin k → ℝ := fun l => 2 * a l - 1 with hy
  have hN : expRange k y ^ 2 ≤ 1 := pow_le_one₀ (gain_experts.N_nonneg y)
    (expRange_le_one fun l => ⟨by simp only [hy]; linarith [(ha l).1], by simp only [hy]; linarith [(ha l).2]⟩)
  have hw1 : 0 ≤ w + 1 := by linarith
  have hw2 : 0 ≤ w + expRange k y ^ 2 := by positivity
  have h1 := homValue_mean gain_experts hC hT (.node y .leaf .leaf) S hw
  rw [FairTree.mean_node, FairTree.mean_leaf, FairTree.mean_leaf] at h1
  have h2 := homValue_anti gain_experts hC hT (S + y) hw2 (by linarith : w + expRange k y ^ 2 ≤ w + 1)
  have h3 := homValue_anti gain_experts hC hT (S - y) hw2 (by linarith : w + expRange k y ^ 2 ≤ w + 1)
  have h4 := value_le_of_const hC hT (S := fun l => -2 * (s l + a l)) (S' := S - y) (-1)
    (fun l => by simp only [hS, hy, Pi.sub_apply]; ring) hw1
  have h5 := value_le_of_const hC hT (S := fun l => -2 * (s l + (1 - a l))) (S' := S + y) (-1)
    (fun l => by simp only [hS, hy, Pi.add_apply]; ring) hw1
  -- the means
  have h6 : (∑ l, -2 * (s l + a l)) / (k : ℝ) + (∑ l, -2 * (s l + (1 - a l))) / k = 2 * ((∑ l, S l) / k) - 2 := by
    have hk := k_pos (k := k)
    have e : ∑ l, (-2 * (s l + a l) + -2 * (s l + (1 - a l))) = 2 * ∑ l, S l - 2 * k := by
      rw [Finset.sum_congr rfl fun l _ => (by simp only [hS]; ring :
        -2 * (s l + a l) + -2 * (s l + (1 - a l)) = 2 * S l - 2), Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
      ring
    rw [← add_div, ← Finset.sum_add_distrib, e]
    field_simp
  -- the least values
  have h7 : ⨅ l, S l = -2 * s i := iInf_eq_of (fun l => by simp only [hS]; linarith [hi l]) (i := i) rfl
  have h8 : ⨅ l, -2 * (s l + a l) ≤ -2 * (s i + a i) := ciInf_le (Set.finite_range _).bddBelow i
  have h9 : ⨅ l, -2 * (s l + (1 - a l)) ≤ -2 * (s j + (1 - a j)) := ciInf_le (Set.finite_range _).bddBelow j
  rw [hj] at h9
  simp only [excessR]
  rw [expGain_eq, expGain_eq, expGain_eq S, h7]
  linarith

/-! ## The three properties -/

/-- The tree with one leaf. -/
theorem excess_nonneg (g : List ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ excess C k g w := by
  have h := le_homValue gain_experts hC hT (fun i => -2 * vec k g i) hw
  rw [excess]
  linarith

/-- All the steps of a tree multiplied by `2`. -/
theorem excess_double (g : List ℕ) {w : ℝ} (hw : 0 ≤ w) :
    excess C k (g.map (2 * ·)) (4 * w) = 2 * excess C k g w := by
  have e : (fun i => -2 * vec k (g.map (2 * ·)) i) = (2 : ℝ) • fun i => -2 * vec k g i := by
    funext i
    have h : (((g.map (2 * ·)).drop i).sum : ℕ) = 2 * (g.drop i).sum := by rw [← List.map_drop, sum_double]
    simp only [vec, h, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h1 := homValue_smul gain_experts hC hT two_pos (fun i => -2 * vec k g i) hw
  have h2 := gain_experts.smul 2 (fun i => -2 * vec k g i) zero_le_two
  have h3 : √(2 ^ 2 * w) = 2 * √w := by rw [sqrt_mul (by positivity), sqrt_sq zero_le_two]
  rw [excess, excess, e, show 4 * w = 2 ^ 2 * w by ring, h1, h2, h3]
  ring

/-- One step, for a class of moves: `1` is added at the places of `A` or at those of its complement, and the exchanges
that bring the complement to `B` cross gaps equal to `0`. The conditions on the gaps say that both children are in decreasing order.
The class gains `1` when the first place is in both sets. -/
theorem excess_move {c : Cls} (hA : c.A.length = k) {g : List ℕ} (hg : g.length + 1 = k)
    (hsw : ∀ r ∈ c.sw, g.getD r 0 = 0)
    (hdA : ∀ r, c.A.getD r false = false → c.A.getD (r + 1) false = true → 1 ≤ g.getD r 0)
    (hdB : ∀ r, c.B.getD r false = false → c.B.getD (r + 1) false = true → 1 ≤ g.getD r 0) {w : ℝ} (hw : 0 ≤ w) :
    (excess C k (child c.A g) (w + 1) + excess C k (child c.B g) (w + 1)) / 2
        + (((c.A.headD false).toNat * (c.B.headD false).toNat : ℕ) : ℝ) - C * (√(w + 1) - √w)
      ≤ excess C k g w := by
  have hw1 : 0 ≤ w + 1 := by linarith
  obtain ⟨hB, σ, hσ⟩ := exists_perm g c.sw hsw (c.A.map not) (by rw [List.length_map, hA])
  have hBσ : ∀ i, ind k c.B i = 1 - ind k c.A (σ i) := fun i => by
    rw [← ind_not hA]
    exact congrArg (fun b : Bool => (b.toNat : ℝ)) (hσ i).1
  have e1 : excess C k (child c.A g) (w + 1) = excessR C (fun l => vec k g l + ind k c.A l) (w + 1) :=
    excessR_const hC hT _ (vec_child hA hg hdA) hw1
  have e2 : excess C k (child c.B g) (w + 1) = excessR C (fun l => vec k g l + (1 - ind k c.A l)) (w + 1) := by
    rw [← excessR_perm hC hT σ _ hw1]
    refine excessR_const hC hT (-((c.B.getD g.length false).toNat : ℝ)) (fun i => (vec_child hB hg hdB i).trans ?_) hw1
    change vec k g i + ind k c.B i + -((c.B.getD g.length false).toNat : ℝ) = _
    rw [hBσ, (hσ i).2]
  -- the first place is a leader
  let o : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
  have ho : ∀ l, vec k g l ≤ vec k g o := fun l => Nat.cast_le.2 (sum_drop_le g l)
  rw [e1, e2]
  by_cases h : c.A.headD false = true ∧ c.B.headD false = true
  · have a1 : ind k c.A o = 1 := by
      have h1 : c.A.getD 0 false = true := (headD_eq _).symm.trans h.1
      change ((c.A.getD 0 false).toNat : ℝ) = 1
      rw [h1]
      norm_num
    have a2 : ind k c.B o = 1 := by
      have h1 : c.B.getD 0 false = true := (headD_eq _).symm.trans h.2
      change ((c.B.getD 0 false).toNat : ℝ) = 1
      rw [h1]
      norm_num
    have a3 := hBσ o
    have h1 := excessR_step hC hT (vec k g) (ind k c.A) (ind_mem k c.A) ho (hσ o).2 hw
    rw [h.1, h.2]
    refine le_trans (le_of_eq ?_) h1
    have a4 : ind k c.A (σ o) = 0 := by linarith
    rw [a1, a4]
    norm_num
  · have h0 : (c.A.headD false).toNat * (c.B.headD false).toNat = 0 := by
      cases h1 : c.A.headD false
      · exact Nat.zero_mul _
      · cases h2 : c.B.headD false
        · exact Nat.mul_zero _
        · exact absurd ⟨h1, h2⟩ h
    have h1 := excessR_step hC hT (vec k g) (ind k c.A) (ind_mem k c.A) ho rfl hw
    rw [h0]
    refine le_trans (le_of_eq ?_) h1
    rw [sub_self, Nat.cast_zero]

end HorizonPrices.Flow
