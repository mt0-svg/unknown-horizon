/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Cone
public import HorizonPrices.Upper.Four.Deriv
public import HorizonPrices.Upper.Potential
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# From the check to the price

The conditions of `expertPrice_le_of_potential` do not change when the experts are permuted. For
`y` in increasing order they are the polynomials of `form` at `l = (1 - (y₃ - y₀)/R, (y₁ - y₀)/R, (y₂ - y₁)/R, (y₃ - y₂)/R)`
(`step_sorted`, `low_sorted`, `edge_sorted`). A set and its complement give the same second derivative, so the eight sets without
the last place are enough.
-/

open Finset UnknownHorizon

namespace HorizonPrices.Four

/-- The check accepts every condition. -/
structure Accepted (c : Cert) : Prop where
  d_pos : 1 ≤ c.d
  rn_pos : 0 < c.rn
  rd_pos : 0 < c.rd
  pd_pos : 0 < c.pd
  step : ∀ A ∈ [[], [0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2]], Checked c (.step A)
  low : Checked c .low
  edge : Checked c .edge

/-! ## Symmetry -/

theorem coord_comp (c : Cert) (y : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) : coord c (y ∘ π) = coord c y ∘ π := funext fun i => by
  simp only [coord, Function.comp_apply, Equiv.sum_comp π y]

theorem radial_comp (c : Cert) (Y : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    radial c (List.ofFn (Y ∘ π)) = radial c (List.ofFn Y) :=
  poly_perm (fun a b c => by simp only [ringOps]; ring) _ _ _ (Equiv.Perm.ofFn_comp_perm π Y)

theorem value_comp (c : Cert) (Y : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    value c (List.ofFn (Y ∘ π)) = value c (List.ofFn Y) :=
  poly_perm (fun a b c => by simp only [ringOps]; ring) _ _ _ (Equiv.Perm.ofFn_comp_perm π Y)

theorem line_comp (c : Cert) (Y U : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    line c (onLine (Y ∘ π) (U ∘ π) 0) = line c (onLine Y U 0) :=
  poly_perm (fun a b c => by
    simp only [jet, ringOps, Jet.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring) _ _ _ (Equiv.Perm.ofFn_comp_perm π fun i => (⟨Y i + 0 * U i, U i, 0⟩ : Jet ℝ))

/-- A direction multiplied by `k`. -/
theorem line_scale (c : Cert) (Y U : Fin 4 → ℝ) (k : ℝ) : line c (onLine Y (fun i => k * U i) 0)
    = ⟨(line c (onLine Y U 0)).v, k * (line c (onLine Y U 0)).d, k ^ 2 * (line c (onLine Y U 0)).e⟩ := by
  refine (Rel.scale k).poly ?_ (fun a W => ?_) c.C c.d
  · simp [onLine, List.ofFn_succ]
  · simp [ringOps]

/-! ## The coordinates of a sorted vector -/

/-- `l` -/
noncomputable def bary (c : Cert) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1 - c.rd / c.rn * (y 3 - y 0), c.rd / c.rn * (y 1 - y 0), c.rd / c.rn * (y 2 - y 1), c.rd / c.rn * (y 3 - y 2)]

section Sorted

variable {c : Cert} (h : Accepted c) {y : Fin 4 → ℝ} (hy : Monotone y) (hR : y 3 - y 0 ≤ c.rn / c.rd)
include h

theorem rho_pos : (0 : ℝ) < c.rd / c.rn := div_pos (by exact_mod_cast h.rd_pos) (by exact_mod_cast h.rn_pos)

include hy hR in
theorem bary_nonneg (i : Fin 4) : 0 ≤ bary c y i := by
  have h0 := rho_pos h
  have hrn : (0 : ℝ) < c.rn := by exact_mod_cast h.rn_pos
  have hrd : (0 : ℝ) < c.rd := by exact_mod_cast h.rd_pos
  have h1 : (c.rd / c.rn : ℝ) * (y 3 - y 0) ≤ 1 := (mul_le_mul_of_nonneg_left hR h0.le).trans_eq (by field_simp)
  have e1 := hy (show (0 : Fin 4) ≤ 1 by decide)
  have e2 := hy (show (1 : Fin 4) ≤ 2 by decide)
  have e3 := hy (show (2 : Fin 4) ≤ 3 by decide)
  fin_cases i
  · simpa [bary] using h1
  · simpa [bary] using mul_nonneg h0.le (sub_nonneg.2 e1)
  · simpa [bary] using mul_nonneg h0.le (sub_nonneg.2 e2)
  · simpa [bary] using mul_nonneg h0.le (sub_nonneg.2 e3)

omit h in
theorem lin_sum : lin (ringOps ℝ) [1, 1, 1, 1] [bary c y 0, bary c y 1, bary c y 2, bary c y 3] = 1 := by
  simp [lin, ringOps, bary]
  ring

omit h in
theorem lin_coord : [lin (ringOps ℝ) [0, -3, -2, -1] [bary c y 0, bary c y 1, bary c y 2, bary c y 3],
    lin (ringOps ℝ) [0, 1, -2, -1] [bary c y 0, bary c y 1, bary c y 2, bary c y 3],
    lin (ringOps ℝ) [0, 1, 2, -1] [bary c y 0, bary c y 1, bary c y 2, bary c y 3],
    lin (ringOps ℝ) [0, 1, 2, 3] [bary c y 0, bary c y 1, bary c y 2, bary c y 3]] = List.ofFn (coord c y) := by
  simp only [List.ofFn_succ, List.ofFn_zero, coord, Fin.sum_univ_four, lin, ringOps, bary, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

omit h in
theorem line_data (Y : Fin 4 → ℝ) (a₀ a₁ a₂ a₃ : ℤ) :
    List.zipWith (fun y u => (⟨y, (ringOps ℝ).smul u 1, (ringOps ℝ).zero⟩ : Jet ℝ)) (List.ofFn Y) [a₀, a₁, a₂, a₃]
      = onLine Y ![(a₀ : ℝ), a₁, a₂, a₃] 0 := by
  simp [onLine, ringOps, List.ofFn_succ]

include hy hR

theorem step_sorted {A : List ℕ} (hA : A ∈ [[], [0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2]]) :
    (c.rd : ℝ) ^ 2 * (line c (onLine (coord c y) (fun i => (cond (A.contains i.1) 4 0 : ℤ) - (A.length : ℝ)) 0)).e
      ≤ c.rn ^ 2 * radial c (List.ofFn (coord c y)) := by
  have h1 := form_nonneg h.d_pos (h.step A hA) (bary_nonneg h hy hR) fun e => by cases e
  have e : (fun i : Fin 4 => (cond (A.contains i.1) 4 0 : ℤ) - (A.length : ℝ))
      = ![(((cond (A.contains 0) 4 0 : ℤ) - (A.length : ℤ) : ℤ) : ℝ), ((cond (A.contains 1) 4 0 : ℤ) - (A.length : ℤ) : ℤ),
        ((cond (A.contains 2) 4 0 : ℤ) - (A.length : ℤ) : ℤ), ((cond (A.contains 3) 4 0 : ℤ) - (A.length : ℤ) : ℤ)] :=
    funext fun i => by fin_cases i <;> simp
  rw [e, ← line_data]
  simp only [form, lin_sum, lin_coord] at h1
  change 0 ≤ ((c.rn ^ 2 : ℤ) : ℝ) * radial c (List.ofFn (coord c y)) + ((-c.rd ^ 2 : ℤ) : ℝ) * (line c _).e at h1
  push_cast at h1
  simp only [List.map_cons, List.map_nil] at h1
  linarith

theorem low_sorted : (∑ j, y j) / 4 - y 0 - c.pn / c.pd ≤ potential c y := by
  have h1 := form_nonneg h.d_pos h.low (bary_nonneg h hy hR) fun e => by cases e
  simp only [form, lin_sum, lin_coord] at h1
  change 0 ≤ ((4 * c.rd * c.pd : ℤ) : ℝ) * value c (List.ofFn (coord c y)) + ((2 ^ c.s : ℤ) : ℝ) *
    (_ * pow (ringOps ℝ) 1 (c.d - 1)) at h1
  have hrn : (0 : ℝ) < c.rn := by exact_mod_cast h.rn_pos
  have hrd : (0 : ℝ) < c.rd := by exact_mod_cast h.rd_pos
  have hpd : (0 : ℝ) < c.pd := by exact_mod_cast h.pd_pos
  have hs : (0 : ℝ) < 2 ^ c.s := by positivity
  have e : lin (ringOps ℝ) [4 * c.rd * c.pn, 4 * c.rd * c.pn - 3 * c.rn * c.pd, 4 * c.rd * c.pn - 2 * c.rn * c.pd,
      4 * c.rd * c.pn - c.rn * c.pd] [bary c y 0, bary c y 1, bary c y 2, bary c y 3]
      = 4 * c.rd * c.pd * (c.pn / c.pd - ((∑ j, y j) / 4 - y 0)) := by
    simp only [lin, ringOps, bary, Fin.sum_univ_four]
    simp
    field_simp
    ring
  rw [e, pow_one_ring, mul_one] at h1
  push_cast at h1
  have h2 : 0 ≤ 4 * c.rd * c.pd * 2 ^ c.s * (potential c y + (c.pn / c.pd - ((∑ j, y j) / 4 - y 0))) := by
    refine h1.trans_eq ?_
    rw [potential]
    field_simp
  have h3 := nonneg_of_mul_nonneg_right h2 (by positivity)
  linarith

theorem edge_sorted (h3 : y 3 - y 0 = c.rn / c.rd) : 1 / 4 < fderiv ℝ (potential c) y (Pi.single 3 1) := by
  have hrn : (0 : ℝ) < c.rn := by exact_mod_cast h.rn_pos
  have hrd : (0 : ℝ) < c.rd := by exact_mod_cast h.rd_pos
  have hs : (0 : ℝ) < 2 ^ c.s := by positivity
  have h1 := form_nonneg h.d_pos h.edge (bary_nonneg h hy hR) fun _ => by
    simp only [bary, h3, Matrix.cons_val_zero]
    field_simp
    ring
  simp only [form, lin_sum, lin_coord, line_data] at h1
  change 0 ≤ ((4 * c.rd : ℤ) : ℝ) * (line c _).d + ((-(2 ^ c.s * c.rn + 1) : ℤ) : ℝ) *
    pow (ringOps ℝ) 1 c.d at h1
  rw [pow_one_ring, mul_one] at h1
  have e : coord c (Pi.single 3 1) = fun i => (c.rd / c.rn : ℝ) * ![((-1 : ℤ) : ℝ), (-1 : ℤ), (-1 : ℤ), (3 : ℤ)] i :=
    funext fun i => by
      rw [coord, Fin.sum_univ_four]
      fin_cases i <;> simp; norm_num
  rw [fderiv_potential, e, line_scale]
  generalize (line c (onLine (coord c y) ![((-1 : ℤ) : ℝ), ((-1 : ℤ) : ℝ), ((-1 : ℤ) : ℝ), ((3 : ℤ) : ℝ)] 0)).d = D at h1 ⊢
  push_cast at h1 ⊢
  have h4 : 2 ^ c.s * c.rn < 4 * (c.rd * D) := by linarith
  have h5 : (2 ^ c.s : ℝ)⁻¹ * (c.rd / c.rn * D) = (c.rd * D) / (2 ^ c.s * c.rn) := by field_simp
  rw [h5, lt_div_iff₀ (by positivity)]
  linarith

end Sorted

/-! ## Every vector -/

section All

variable {c : Cert} (h : Accepted c) {y : Fin 4 → ℝ} (hR : ∀ i j, y i - y j ≤ c.rn / c.rd)
include h hR

/-- Condition `(i)` for a set without the last place, on a sorted vector. -/
theorem second_le_sorted (hy : Monotone y) {a : Fin 4 → ℝ} (ha : ∀ i, a i = 0 ∨ a i = 1) :
    (line c (onLine (coord c y) (coord c a) 0)).e ≤ radial c (List.ofFn (coord c y)) := by
  have hrn : (0 : ℝ) < c.rn := by exact_mod_cast h.rn_pos
  have main : ∀ a : Fin 4 → ℝ, (∀ i, a i = 0 ∨ a i = 1) → a 3 = 0 →
      (line c (onLine (coord c y) (coord c a) 0)).e ≤ radial c (List.ofFn (coord c y)) := fun a ha h3 => by
    obtain ⟨A, hA, e⟩ : ∃ A ∈ [[], [0], [1], [0, 1], [2], [0, 2], [1, 2], [0, 1, 2]], ∀ i : Fin 4,
        4 * a i - ∑ j, a j = (cond ((A : List ℕ).contains i.1) 4 0 : ℤ) - (A.length : ℝ) := by
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> rcases ha 2 with h2 | h2
      · exact ⟨[], by simp, fun i => by fin_cases i <;> simp [Fin.sum_univ_four, h0, h1, h2, h3]⟩
      · exact ⟨[2], by simp, fun i => by fin_cases i <;> simp [Fin.sum_univ_four, h0, h1, h2, h3]⟩
      · exact ⟨[1], by simp, fun i => by fin_cases i <;> simp [Fin.sum_univ_four, h0, h1, h2, h3]⟩
      · exact ⟨[1, 2], by simp, fun i => by fin_cases i <;> simp [Fin.sum_univ_four, h0, h1, h2, h3] <;> norm_num⟩
      · exact ⟨[0], by simp, fun i => by fin_cases i <;> simp [Fin.sum_univ_four, h0, h1, h2, h3]⟩
      · exact ⟨[0, 2], by simp, fun i => by fin_cases i <;> simp [Fin.sum_univ_four, h0, h1, h2, h3] <;> norm_num⟩
      · exact ⟨[0, 1], by simp, fun i => by fin_cases i <;> simp [Fin.sum_univ_four, h0, h1, h2, h3] <;> norm_num⟩
      · exact ⟨[0, 1, 2], by simp, fun i => by fin_cases i <;> simp [Fin.sum_univ_four, h0, h1, h2, h3] <;> norm_num⟩
    have h1 := step_sorted h hy (hR 3 0) hA
    have e1 : coord c a = fun i => (c.rd / c.rn : ℝ) * ((cond (A.contains i.1) 4 0 : ℤ) - (A.length : ℝ)) :=
      funext fun i => by rw [coord, e]
    rw [e1, line_scale]
    refine le_of_mul_le_mul_left (a := (c.rn : ℝ) ^ 2) (le_trans (le_of_eq ?_) h1) (by positivity)
    field_simp
  rcases ha 3 with h3 | h3
  · exact main a ha h3
  · have h1 := main (fun i => 1 - a i) (fun i => (ha i).elim (fun e => .inr (by rw [e, sub_zero]))
      fun e => .inl (by rw [e, sub_self])) (by rw [h3, sub_self])
    have e : coord c (fun i => 1 - a i) = fun i => (-1 : ℝ) * coord c a i := funext fun i => by
      simp only [coord, Fin.sum_univ_four]
      ring
    rw [e, line_scale] at h1
    linarith

/-- Condition `(i)`. -/
theorem second_le {a : Fin 4 → ℝ} (ha : ∀ i, a i = 0 ∨ a i = 1) :
    (line c (onLine (coord c y) (coord c a) 0)).e ≤ radial c (List.ofFn (coord c y)) := by
  have h1 := second_le_sorted (y := y ∘ Tuple.sort y) h (fun i j => hR _ _) (Tuple.monotone_sort y)
    (a := a ∘ Tuple.sort y) fun i => ha _
  rwa [coord_comp, coord_comp, line_comp, radial_comp] at h1

/-- Condition `(ii)`. -/
theorem low_le (i : Fin 4) : (∑ j, y j) / 4 - y i - c.pn / c.pd ≤ potential c y := by
  have h1 := low_sorted (y := y ∘ Tuple.sort y) h (Tuple.monotone_sort y) (hR _ _)
  have h2 : (y ∘ Tuple.sort y) 0 ≤ y i := by
    have := Tuple.monotone_sort y (Fin.zero_le ((Tuple.sort y)⁻¹ i))
    simpa using this
  rw [potential, coord_comp, value_comp, ← potential] at h1
  simp only [Function.comp_apply, Equiv.sum_comp (Tuple.sort y) y] at h1 h2
  linarith

/-- Condition `(iii)`: a permutation that sorts `y` and sends the last place to `i`. -/
theorem lt_edge {i j : Fin 4} (hij : y i - y j = c.rn / c.rd) : 1 / 4 < fderiv ℝ (potential c) y (Pi.single i 1) := by
  set π := Tuple.sort y with hπ
  have hm : Monotone (y ∘ π) := Tuple.monotone_sort y
  have hi : ∀ m, y m ≤ y i := fun m => by linarith [hR m j]
  have hj : ∀ m, y j ≤ y m := fun m => by linarith [hR i m]
  have e3 : y (π 3) = y i := le_antisymm (hi _) (by
    have := hm (Fin.le_last (π⁻¹ i))
    simpa using this)
  have e0 : y (π 0) = y j := le_antisymm (by
    have := hm (Fin.zero_le (π⁻¹ j))
    simpa using this) (hj _)
  set τ := π * Equiv.swap (π⁻¹ i) 3 with hτ
  have ht3 : τ 3 = i := by simp [hτ]
  have hy : y ∘ τ = y ∘ π := funext fun m => by
    simp only [hτ, Function.comp_apply, Equiv.Perm.mul_apply]
    rcases eq_or_ne m 3 with rfl | h3
    · rw [Equiv.swap_apply_right, e3]
      simp
    rcases eq_or_ne m (π⁻¹ i) with rfl | h4
    · rw [Equiv.swap_apply_left, e3]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne h4 h3]
  have h1 := edge_sorted (y := y ∘ τ) h (hy ▸ hm) (hR _ _) (by
    rw [hy]
    simp only [Function.comp_apply]
    rw [e3, e0, hij])
  have e : (Pi.single 3 1 : Fin 4 → ℝ) = (Pi.single i 1 : Fin 4 → ℝ) ∘ τ := funext fun m => by
    simp only [Function.comp_apply, Pi.single_apply, ← ht3, τ.injective.eq_iff]
  rwa [fderiv_potential, e, coord_comp, coord_comp, line_comp, ← fderiv_potential] at h1

end All

/-- **The bound of an accepted certificate.** -/
theorem expertPrice_four_le {c : Cert} (h : Accepted c) : expertPrice 4 ≤ ((c.pn / c.pd : ℝ) : EReal) := by
  have hs : (0 : ℝ) ≤ (2 ^ c.s)⁻¹ := by positivity
  refine expertPrice_le_of_potential (R := c.rn / c.rd) (by norm_num)
    (div_pos (by exact_mod_cast h.rn_pos) (by exact_mod_cast h.rd_pos)) (contDiff_potential c)
    (fun y a => by rw [potential, coord_const, ← potential]) (fun y hy A => ?_) (fun y hy i => ?_) fun y hy i j hij => ?_
  · rw [fderiv2_potential, fderiv_self_sub]
    exact mul_le_mul_of_nonneg_left (second_le h hy fun i => by
      by_cases hi : i ∈ A
      · exact .inr (ite_eq_left hi)
      · exact .inl (ite_eq_right hi)) hs
  · exact_mod_cast low_le h hy i
  · exact_mod_cast lt_edge h hy hij

end HorizonPrices.Four
