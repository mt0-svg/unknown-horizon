/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import HorizonPrices.Experts.Flow.Pack
public import HorizonPrices.Upper.Four.Rel
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# One evaluation shows the signs of the coefficients

On a piece, a condition is a homogeneous polynomial `P` of degree `d` in four variables, with integer coefficients. At
`x = (1, X, X^m, X^(m²))`, `X = 2^β`, `m = d + 1`, distinct monomials of degree `d` are distinct powers of `X`. If the coefficients
are below `2^(β - 1)` in size, the digits of `P(x) + ∑ 2^(β - 1) X^i` in base `X` are the coefficients plus `2^(β - 1)`, and the
highest bit of a digit is the sign of the coefficient (`coeff_nonneg`). `leaf_spec` is the conclusion for `leafCheck`.
-/

open Finset MvPolynomial

namespace HorizonPrices.Four

/-! ## Digits -/

theorem digit_sum {β : ℕ} {F : ℕ → ℕ} (hF : ∀ i, F i < 2 ^ β) {j n : ℕ} (h : j < n) :
    (∑ i ∈ range n, F i * 2 ^ (β * i)) / 2 ^ (β * j) % 2 ^ β = F j := by
  obtain ⟨q, hq⟩ := Flow.sum_digits_split (β := β) (F := F) j n h
  rw [hq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Flow.sum_digits_lt hF j), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hF j)]

/-- The number with the digit `2^(β - 1)` at `n` places. -/
theorem half_sum {β : ℕ} (hβ : 1 ≤ β) (n : ℕ) :
    (2 ^ (β * n) - 1) / (2 ^ β - 1) * 2 ^ (β - 1) = ∑ i ∈ range n, 2 ^ (β - 1) * 2 ^ (β * i) := by
  have h2 : 2 ≤ 2 ^ β := (pow_one 2).ge.trans (Nat.pow_le_pow_right two_pos hβ)
  rw [pow_mul, ← Nat.geomSum_eq h2, mul_comm, mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_mul]

theorem sign_of_and {β : ℕ} (hβ : 1 ≤ β) {c : ℕ → ℤ} (hc : ∀ i, |c i| < 2 ^ (β - 1)) {n y : ℕ}
    (hy : (∑ i ∈ range n, c i * 2 ^ (β * i)) + ((∑ i ∈ range n, 2 ^ (β - 1) * 2 ^ (β * i) : ℕ) : ℤ) = y)
    (h : y &&& ∑ i ∈ range n, 2 ^ (β - 1) * 2 ^ (β * i) = ∑ i ∈ range n, 2 ^ (β - 1) * 2 ^ (β * i)) {j : ℕ} (hj : j < n) :
    0 ≤ c j := by
  have hpow : 2 ^ β = 2 * 2 ^ (β - 1) := by rw [← pow_succ', Nat.sub_add_cancel hβ]
  have hpos : 0 < 2 ^ (β - 1) := by positivity
  have hD : ∀ i, (((c i + 2 ^ (β - 1)).toNat : ℕ) : ℤ) = c i + 2 ^ (β - 1) := fun i =>
    Int.toNat_of_nonneg (by linarith [neg_abs_le (c i), hc i])
  have hlt : ∀ i, (c i + 2 ^ (β - 1)).toNat < 2 ^ β := fun i => by
    zify
    rw [hD]
    have h1 : (2 : ℤ) ^ β = 2 * 2 ^ (β - 1) := by exact_mod_cast hpow
    linarith [le_abs_self (c i), hc i]
  have e : y = ∑ i ∈ range n, (c i + 2 ^ (β - 1)).toNat * 2 ^ (β * i) := by
    zify
    rw [← hy]
    push_cast
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hD, add_mul]
  have h1 := Flow.digit_and (β := β) y (∑ i ∈ range n, 2 ^ (β - 1) * 2 ^ (β * i)) j
  rw [h, digit_sum (F := fun _ => 2 ^ (β - 1)) (fun _ => by omega) hj, e, digit_sum hlt hj] at h1
  have h2 : 2 ^ (β - 1) ≤ (c j + 2 ^ (β - 1)).toNat := h1.le.trans Nat.and_le_left
  zify at h2
  rw [hD] at h2
  linarith

/-! ## Coefficients -/

/-- The polynomials on a piece. -/
abbrev Poly := MvPolynomial (Fin 4) ℤ

/-- The place of a monomial. -/
def place (m : ℕ) (α : Fin 4 →₀ ℕ) : ℕ := α 1 + m * (α 2 + m * α 3)

theorem split_eq {m a b a' b' : ℕ} (ha : a < m) (ha' : a' < m) (h : a + m * b = a' + m * b') : a = a' ∧ b = b' := by
  have h1 := congrArg (· % m) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt ha) (Nat.add_left_cancel h)⟩

theorem coeff_nonneg {P : Poly} {d β : ℕ} (hP : P.IsHomogeneous d) (hβ : 1 ≤ β) (hb : ∀ α, |P.coeff α| < 2 ^ (β - 1)) {y : ℕ}
    (hy : eval ![1, 2 ^ β, 2 ^ (β * (d + 1)), 2 ^ (β * (d + 1) ^ 2)] P
      + ((∑ i ∈ range ((d + 1) ^ 3), 2 ^ (β - 1) * 2 ^ (β * i) : ℕ) : ℤ) = y)
    (h : y &&& ∑ i ∈ range ((d + 1) ^ 3), 2 ^ (β - 1) * 2 ^ (β * i) = ∑ i ∈ range ((d + 1) ^ 3), 2 ^ (β - 1) * 2 ^ (β * i))
    (α : Fin 4 →₀ ℕ) : 0 ≤ P.coeff α := by
  set m := d + 1 with hm
  have hdeg : ∀ α ∈ P.support, α 0 + α 1 + α 2 + α 3 = d := fun α hα => by
    by_contra h1
    refine mem_support_iff.1 hα (hP.coeff_eq_zero fun h2 => h1 ?_)
    rw [← h2, Finsupp.degree_eq_sum, Fin.sum_univ_four]
  have hlt : ∀ α ∈ P.support, place m α < m ^ 3 := fun α hα => by
    have h1 := hdeg α hα
    have h2 : α 2 + m * α 3 + 1 ≤ m * m := by
      have : m * (α 3 + 1) ≤ m * m := Nat.mul_le_mul_left m (by omega)
      rw [mul_add, mul_one] at this
      omega
    have h3 : m * (α 2 + m * α 3 + 1) ≤ m * (m * m) := Nat.mul_le_mul_left m h2
    rw [mul_add, mul_one] at h3
    rw [place, pow_succ', pow_two]
    omega
  have hinj : ∀ α ∈ P.support, ∀ α' ∈ P.support, place m α = place m α' → α = α' := fun α hα α' hα' h1 => by
    have h2 := hdeg α hα
    have h3 := hdeg α' hα'
    obtain ⟨e1, h4⟩ := split_eq (by omega) (by omega) h1
    obtain ⟨e2, e3⟩ := split_eq (by omega) (by omega) h4
    ext i
    fin_cases i
    · change α 0 = α' 0
      omega
    · exact e1
    · exact e2
    · exact e3
  -- the coefficient at a place
  set c : ℕ → ℤ := fun i => ∑ α ∈ P.support with place m α = i, P.coeff α with hc
  have hc1 : ∀ α ∈ P.support, c (place m α) = P.coeff α := fun α hα => by
    rw [hc]
    exact sum_eq_single_of_mem α (mem_filter.2 ⟨hα, rfl⟩) fun α' h1 h2 =>
      absurd (hinj α' (mem_filter.1 h1).1 α hα (mem_filter.1 h1).2) h2
  have hcb : ∀ i, |c i| < 2 ^ (β - 1) := fun i => by
    by_cases h1 : ∃ α ∈ P.support, place m α = i
    · obtain ⟨α, hα, rfl⟩ := h1
      rw [hc1 α hα]
      exact hb α
    · have h2 : c i = 0 := sum_eq_zero fun α h2 => absurd ⟨α, mem_filter.1 h2⟩ h1
      rw [h2, abs_zero]
      positivity
  have hval : eval ![1, 2 ^ β, 2 ^ (β * m), 2 ^ (β * m ^ 2)] P = ∑ i ∈ range (m ^ 3), c i * 2 ^ (β * i) := by
    rw [eval_eq']
    have e : ∀ α : Fin 4 →₀ ℕ, ∏ i, (![1, 2 ^ β, 2 ^ (β * m), 2 ^ (β * m ^ 2)] : Fin 4 → ℤ) i ^ α i = 2 ^ (β * place m α) :=
      fun α => by
        rw [Fin.prod_univ_four]
        simp only [Matrix.cons_val]
        rw [one_pow, one_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, place]
        congr 1
        ring
    simp only [e]
    rw [← sum_fiberwise_of_maps_to (g := place m) (t := range (m ^ 3)) fun α hα => mem_range.2 (hlt α hα)]
    refine sum_congr rfl fun i _ => ?_
    rw [hc, sum_mul]
    exact sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2]
  by_cases hα : α ∈ P.support
  · rw [← hc1 α hα]
    exact sign_of_and hβ hcb (by rw [← hval]; exact hy) h (hlt α hα)
  · rw [notMem_support_iff.1 hα]

/-! ## The bound of the coefficients -/

/-- `b` is the value at `1` of a polynomial whose coefficients bound those of `p`. -/
def Bounds (_ : ℕ) (p : Poly) (b : ℕ) : Prop :=
  ∃ Q : MvPolynomial (Fin 4) ℕ, (∀ α, |p.coeff α| ≤ (Q.coeff α : ℤ)) ∧ eval (fun _ => 1) Q = b

theorem Bounds.le {n : ℕ} {p : Poly} {b : ℕ} (h : Bounds n p b) (α : Fin 4 →₀ ℕ) : |p.coeff α| ≤ (b : ℤ) := by
  obtain ⟨Q, h1, rfl⟩ := h
  refine (h1 α).trans (Int.ofNat_le.2 ?_)
  rw [eval_eq']
  simp only [one_pow, prod_const_one, mul_one]
  by_cases hα : α ∈ Q.support
  · exact single_le_sum (f := fun α => Q.coeff α) (fun _ _ => Nat.zero_le _) hα
  · rw [notMem_support_iff.1 hα]
    exact Nat.zero_le _

theorem intCast_eq_C (c : ℤ) : (c : Poly) = C c := (map_intCast (C : ℤ →+* Poly) c).symm

theorem intCast_mul (c : ℤ) (p : Poly) (α : Fin 4 →₀ ℕ) : ((c : Poly) * p).coeff α = c * p.coeff α := by
  rw [intCast_eq_C, coeff_C_mul]

theorem rel_bounds : Rel (ringOps Poly) bndOps Bounds where
  zero _ := ⟨0, fun α => by simp [ringOps], by simp [bndOps]⟩
  one := ⟨1, fun α => by
    simp only [ringOps, coeff_one]
    split_ifs <;> simp, by simp [bndOps]⟩
  add := by
    rintro _ p _ q _ ⟨P, h1, rfl⟩ ⟨Q, h2, rfl⟩
    refine ⟨P + Q, fun α => ?_, map_add _ _ _⟩
    simp only [ringOps, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h1 α) (h2 α))
  mul := by
    rintro _ _ p _ q _ ⟨P, h1, rfl⟩ ⟨Q, h2, rfl⟩
    refine ⟨P * Q, fun α => ?_, map_mul _ _ _⟩
    simp only [ringOps, coeff_mul, Nat.cast_sum, Nat.cast_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) (Int.natCast_nonneg _)
  smul := by
    rintro c _ p _ ⟨P, h1, rfl⟩
    refine ⟨C c.natAbs * P, fun α => ?_, by rw [map_mul, eval_C]; rfl⟩
    simp only [ringOps, intCast_mul, coeff_C_mul, Nat.cast_mul, abs_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (h1 α) (abs_nonneg _)

/-! ## The coordinates of a piece -/

/-- The coordinate `r` of `∑ x_k v_k`: `comb` over a ring. -/
def combR {S : Type} [CommRing S] (X : List S) (V : List (List ℕ)) (r : ℕ) : S :=
  (List.zipWith (fun x v => x * ((v.getD r 0 : ℕ) : S)) X V).sum

theorem map_combR {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (X : List S) (V : List (List ℕ)) (r : ℕ) :
    φ (combR X V r) = combR (X.map φ) V r := by
  induction X generalizing V with
  | nil => simp [combR]
  | cons x X ih =>
    cases V with
    | nil => simp [combR]
    | cons v V =>
      have := ih V
      simp only [combR, List.map_cons, List.zipWith_cons_cons, List.sum_cons, map_add, map_mul, map_natCast] at this ⊢
      rw [this]

theorem combR_nat (X : List ℕ) (V : List (List ℕ)) (r : ℕ) : combR (X.map (Nat.cast : ℕ → ℤ)) V r = (comb X V r : ℕ) := by
  induction X generalizing V with
  | nil => simp [combR, comb]
  | cons x X ih =>
    cases V with
    | nil => simp [combR, comb]
    | cons v V =>
      have := ih V
      simp only [combR, comb, List.map_cons, List.zipWith_cons_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul] at this ⊢
      rw [this]

theorem combR_rel {R : Poly → ℕ → Prop} (h0 : R 0 0) (ha : ∀ {p b q c}, R p b → R q c → R (p + q) (b + c))
    (hm : ∀ {p b} (n : ℕ), R p b → R (p * (n : Poly)) (b * n)) {X : List Poly} {X' : List ℕ} (h : List.Forall₂ R X X')
    (V : List (List ℕ)) (r : ℕ) : R (combR X V r) (comb X' V r) := by
  induction h generalizing V with
  | nil => simpa [combR, comb] using h0
  | cons hx _ ih =>
    cases V with
    | nil => simpa [combR, comb] using h0
    | cons v V =>
      simp only [combR, comb, List.zipWith_cons_cons, List.sum_cons]
      exact ha (hm _ hx) (ih V)

/-- The four coordinates, as polynomials on the piece. -/
noncomputable def coords (V : List (List ℕ)) : List Poly := [0, 1, 2, 3].map (combR [X 0, X 1, X 2, X 3] V)

theorem natCast_eq_C (n : ℕ) : (n : Poly) = C (n : ℤ) := (map_natCast (C : ℤ →+* Poly) n).symm

theorem coords_homogeneous (V : List (List ℕ)) (r : ℕ) : (combR [X 0, X 1, X 2, X 3] V r : Poly).IsHomogeneous 1 :=
  combR_rel (R := fun p _ => p.IsHomogeneous 1) (isHomogeneous_zero _ _ _) (fun h h' => h.add h')
    (fun n h => by rw [natCast_eq_C]; simpa using h.mul (isHomogeneous_C (Fin 4) (n : ℤ))) (X' := [1, 1, 1, 1])
    (.cons (isHomogeneous_X _ _) (.cons (isHomogeneous_X _ _) (.cons (isHomogeneous_X _ _) (.cons (isHomogeneous_X _ _) .nil)))) V r

theorem coords_bounds (V : List (List ℕ)) (r : ℕ) : Bounds 1 (combR [X 0, X 1, X 2, X 3] V r) (comb [1, 1, 1, 1] V r) := by
  have hX : ∀ i : Fin 4, Bounds 1 (X i : Poly) 1 := fun i =>
    ⟨X i, fun α => by rw [coeff_X, coeff_X]; split_ifs <;> simp, eval_X _⟩
  refine combR_rel (R := Bounds 1) (rel_bounds.zero 1) (fun h h' => rel_bounds.add h h') (fun {p b} n h => ?_)
    (.cons (hX 0) (.cons (hX 1) (.cons (hX 2) (.cons (hX 3) .nil)))) V r
  have h1 := rel_bounds.smul (n : ℤ) h
  simp only [ringOps, bndOps, Int.natAbs_natCast, Int.cast_natCast] at h1
  rw [mul_comm p, mul_comm b]
  exact h1

/-! ## The check of a piece -/

theorem forall₂_map {S T : Type} {R : S → T → Prop} {f : ℕ → S} {g : ℕ → T} (h : ∀ r, R (f r) (g r)) (l : List ℕ) :
    List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons r l ih => exact .cons (h r) ih

theorem rel_homogeneous : Rel (ringOps Poly) (ringOps Poly) fun n p _ => p.IsHomogeneous n where
  zero n := isHomogeneous_zero _ _ n
  one := isHomogeneous_one _ _
  add h h' := h.add h'
  mul h h' := h.mul h'
  smul c n p _ h := by
    have h1 := (isHomogeneous_C (Fin 4) c).mul h
    rw [zero_add] at h1
    rw [← intCast_eq_C] at h1
    exact h1

theorem intOps_eq : intOps = ringOps ℤ := rfl

/-- **A piece that the check accepts**: the polynomial of the condition is nonnegative on it. -/
theorem leaf_spec {c : Cert} (hd : 1 ≤ c.d) {k : Kind} {V : List (List ℕ)} (h : leafCheck c k V = true) {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ form (ringOps ℝ) c k ([0, 1, 2, 3].map (combR [x 0, x 1, x 2, x 3] V)) := by
  set P : Poly := form (ringOps Poly) c k (coords V) with hP
  have hhom : P.IsHomogeneous c.d := rel_homogeneous.form hd k
    (forall₂_map (R := fun (p _ : Poly) => p.IsHomogeneous 1) (g := fun _ => 0) (fun r => coords_homogeneous V r) [0, 1, 2, 3])
  have hbd := rel_bounds.form hd k (forall₂_map (R := Bounds 1) (fun r => coords_bounds V r) [0, 1, 2, 3])
  have hreal : aeval x P = form (ringOps ℝ) c k ([0, 1, 2, 3].map (combR [x 0, x 1, x 2, x 3] V)) :=
    (Rel.ofHom (aeval x : Poly →ₐ[ℤ] ℝ).toRingHom).form hd k (forall₂_map (fun r => by
      rw [map_combR]
      simp) _)
  simp only [leafCheck] at h
  set b := form bndOps c k ([0, 1, 2, 3].map (comb [1, 1, 1, 1] V)) with hb
  set β := b.log2 + 2 with hβ
  have hβ1 : 1 ≤ β := by omega
  have hint : eval ![1, 2 ^ β, 2 ^ (β * (c.d + 1)), 2 ^ (β * (c.d + 1) ^ 2)] P = form intOps c k ([0, 1, 2, 3].map fun r =>
      .ofNat (comb [1, 2 ^ β, 2 ^ (β * (c.d + 1)), 2 ^ (β * (c.d + 1) ^ 2)] V r)) := by
    rw [intOps_eq]
    refine (Rel.ofHom (eval ![1, 2 ^ β, 2 ^ (β * (c.d + 1)), 2 ^ (β * (c.d + 1) ^ 2)] : Poly →+* ℤ)).form hd k
      (forall₂_map (fun r => ?_) _)
    rw [map_combR]
    refine Eq.trans ?_ (combR_nat _ V r)
    simp
  rw [half_sum hβ1] at h
  split at h
  · rename_i y hy
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    have hc := coeff_nonneg (y := y) hhom hβ1 (fun α => (hbd.le α).trans_lt (by exact_mod_cast h.1))
      (by rw [hint]; exact hy) (Nat.eq_of_beq_eq_true h.2)
    rw [← hreal, aeval_def, eval₂_eq']
    refine sum_nonneg fun α _ => mul_nonneg ?_ (prod_nonneg fun i _ => pow_nonneg (hx i) _)
    simpa using hc α
  · exact absurd h Bool.false_ne_true

end HorizonPrices.Four
