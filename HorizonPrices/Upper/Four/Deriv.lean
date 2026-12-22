/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Upper.Four.Rel
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# The potential of a certificate and its derivatives

`potential c y = 2^(-s) F(Y)`, `Y_i = (4 y_i - ∑ y_j) / R`. It is `C²` (`contDiff_potential`). Its first two derivatives in a
direction are what `poly` gives for `jet` (`fderiv_potential`, `fderiv2_potential`), and `Df(y)[y] - f(y)` is `poly` with each term
of degree `m` multiplied by `m - 1` (`fderiv_self_sub`).
-/

open Finset

namespace HorizonPrices.Four

variable {S : Type} [CommRing S]

/-! ## The polynomial at `σ = 1` -/

/-- `F(Y)` -/
def value (c : Cert) (Y : List S) : S := poly (ringOps S) c.C c.d (fun a W => (ringOps S).smul a (pow (ringOps S) 1 W)) Y

/-- `∑ (m - 1) F_m(Y)` -/
def radial (c : Cert) (Y : List S) : S :=
  poly (ringOps S) c.C c.d (fun a W => (ringOps S).smul ((c.d - 1 - W) * a) (pow (ringOps S) 1 W)) Y

/-- `F` and its derivatives along a line. -/
def line (c : Cert) (Z : List (Jet S)) : Jet S :=
  poly (jet (ringOps S)) c.C c.d (fun a W => ⟨(ringOps S).smul a (pow (ringOps S) 1 W), (ringOps S).zero, (ringOps S).zero⟩) Z

theorem pow_one_ring (n : ℕ) : pow (ringOps S) 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, ih]; exact mul_one 1

theorem value_map {T : Type} [CommRing T] (c : Cert) (φ : S →+* T) (Y : List S) : φ (value c Y) = value c (Y.map φ) :=
  (Rel.ofHom φ).poly (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl))
    (fun a W => (Rel.ofHom φ).smul (n := W) a ((Rel.ofHom φ).pow (map_one φ) W)) c.C c.d

theorem line_map {T : Type} [CommRing T] (c : Cert) (φ : S →+* T) (Z : List (Jet S)) :
    JetRel (fun _ x y => φ x = y) c.d (line c Z) (line c (Z.map fun J => ⟨φ J.v, φ J.d, φ J.e⟩)) :=
  (Rel.ofHom φ).jet.poly (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, rfl⟩))
    (fun a W => ⟨(Rel.ofHom φ).smul (n := W) a ((Rel.ofHom φ).pow (map_one φ) W), map_zero φ, map_zero φ⟩) c.C c.d

theorem line_v (c : Cert) (Z : List (Jet S)) : (line c Z).v = value c (Z.map Jet.v) := by
  have h : Rel (jet (ringOps S)) (ringOps S) fun _ J x => J.v = x :=
    { zero := fun _ => rfl
      one := rfl
      add := fun h h' => congrArg₂ _ h h'
      mul := fun h h' => congrArg₂ _ h h'
      smul := fun c _ _ _ h => congrArg _ h }
  exact h.poly (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl)) (fun _ _ => rfl) c.C c.d

/-! ## Along a line -/

theorem rel_deriv : Rel (jet (ringOps (ℝ → ℝ))) (jet (ringOps (ℝ → ℝ)))
    fun _ J _ => (∀ t, HasDerivAt J.v (J.d t) t) ∧ ∀ t, HasDerivAt J.d (J.e t) t where
  zero _ := ⟨fun t => hasDerivAt_const t 0, fun t => hasDerivAt_const t 0⟩
  one := ⟨fun t => hasDerivAt_const t 1, fun t => hasDerivAt_const t 0⟩
  add h h' := ⟨fun t => (h.1 t).add (h'.1 t), fun t => (h.2 t).add (h'.2 t)⟩
  mul h h' := ⟨fun t => ((h.1 t).mul (h'.1 t)).congr_deriv (by simp only [jet, ringOps, Pi.add_apply, Pi.mul_apply]; ring),
    fun t => (((h.1 t).mul (h'.2 t)).add ((h.2 t).mul (h'.1 t))).congr_deriv (by
      simp only [jet, ringOps, Pi.add_apply, Pi.mul_apply, Pi.intCast_apply]
      push_cast
      ring)⟩
  smul c _ _ _ h := ⟨fun t => ((h.1 t).const_mul (c : ℝ)), fun t => ((h.2 t).const_mul (c : ℝ))⟩

/-- The data of the line `Y + t U`. -/
def onLine (Y U : Fin 4 → ℝ) (t : ℝ) : List (Jet ℝ) := List.ofFn fun i => ⟨Y i + t * U i, U i, 0⟩

theorem hasDerivAt_line (c : Cert) (Y U : Fin 4 → ℝ) :
    (∀ t, HasDerivAt (fun t => value c (List.ofFn fun i => Y i + t * U i)) (line c (onLine Y U t)).d t) ∧
      ∀ t, HasDerivAt (fun t => (line c (onLine Y U t)).d) (line c (onLine Y U t)).e t := by
  set Z : List (Jet (ℝ → ℝ)) := List.ofFn fun i => ⟨fun t => Y i + t * U i, fun _ => U i, 0⟩ with hZ
  have h : (∀ t, HasDerivAt (line c Z).v ((line c Z).d t) t) ∧ ∀ t, HasDerivAt (line c Z).d ((line c Z).e t) t := by
    refine rel_deriv.poly (Y' := Z) (List.forall₂_same.2 fun J hJ => ?_) (fun a W => ?_) c.C c.d (g' := fun _ _ => (jet (ringOps (ℝ → ℝ))).zero)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hJ
      exact ⟨fun t => (((hasDerivAt_id t).mul_const (U i)).const_add (Y i)).congr_deriv (one_mul _),
        fun t => hasDerivAt_const t (U i)⟩
    · refine ⟨fun t => ?_, fun t => hasDerivAt_const t 0⟩
      rw [pow_one_ring]
      exact (hasDerivAt_const t ((a : ℝ) * 1))
  have e : ∀ t, JetRel (fun _ (φ : ℝ → ℝ) y => φ t = y) c.d (line c Z) (line c (onLine Y U t)) := fun t => by
    have h1 := line_map c (Pi.evalRingHom (fun _ : ℝ => ℝ) t) Z
    rw [hZ, List.map_ofFn] at h1
    exact h1
  have e0 : (line c Z).v = fun t => value c (List.ofFn fun i => Y i + t * U i) := funext fun t => by
    rw [(e t).1, line_v, onLine, List.map_ofFn]
    rfl
  have e1 : (line c Z).d = fun t => (line c (onLine Y U t)).d := funext fun t => (e t).2.1
  rw [e0, e1] at h
  refine ⟨h.1, fun t => ?_⟩
  rw [← (e t).2.2]
  exact h.2 t

/-! ## Euler's identity -/

theorem rel_homog : Rel (ringOps (ℝ → ℝ)) (ringOps ℝ) fun n φ v => φ 0 = v ∧ HasDerivAt φ (n * v) 0 where
  zero _ := ⟨rfl, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_deriv (mul_zero _).symm⟩
  one := ⟨rfl, (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_deriv (by simp)⟩
  add h h' := ⟨congrArg₂ _ h.1 h'.1, (h.2.add h'.2).congr_deriv (mul_add _ _ _).symm⟩
  mul h h' := ⟨congrArg₂ _ h.1 h'.1, (h.2.mul h'.2).congr_deriv (by
    rw [h.1, h'.1]
    simp only [ringOps]
    push_cast
    ring)⟩
  smul c _ _ _ h := ⟨congrArg _ h.1, (h.2.const_mul (c : ℝ)).congr_deriv (by simp only [ringOps]; ring)⟩

theorem hor_radial {α : Type} {w : ℕ} {x D : ℝ} {X : ℝ → ℝ} (hX : X 0 = x ∧ HasDerivAt X (w * x) 0) {f : α → ℕ → ℝ → ℝ}
    {g : α → ℕ → ℝ} (hf : ∀ a (W : ℕ), HasDerivAt (f a W) (g a W - (D - W) * f a W 0) 0) (l : List α) (W : ℕ) :
    HasDerivAt (hor (ringOps (ℝ → ℝ)) w X f l W)
      (hor (ringOps ℝ) w x g l W - (D - W) * hor (ringOps (ℝ → ℝ)) w X f l W 0) 0 := by
  induction l generalizing W with
  | nil => exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_deriv (by simp [hor, ringOps])
  | cons a l ih =>
    cases hw : Nat.ble w W with
    | false =>
      simp only [hor, hw, Bool.cond_false]
      exact ((hf a W).add (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_deriv (by simp [ringOps])
    | true =>
      simp only [hor, hw, Bool.cond_true]
      refine ((hf a W).add (hX.2.mul (ih (W - w)))).congr_deriv ?_
      have e : ((W - w : ℕ) : ℝ) = W - w := Nat.cast_sub (Nat.le_of_ble_eq_true hw)
      simp only [ringOps, Pi.add_apply, Pi.mul_apply, hX.1, e]
      ring

theorem hasDerivAt_radial (c : Cert) (Y : Fin 4 → ℝ) :
    HasDerivAt (fun t => value c (List.ofFn fun i => Y i + t * Y i)) (radial c (List.ofFn Y) + value c (List.ofFn Y)) 0 := by
  set Z : List (ℝ → ℝ) := List.ofFn fun i t => Y i + t * Y i with hZ
  have hY : List.Forall₂ (fun (φ : ℝ → ℝ) v => φ 0 = v ∧ HasDerivAt φ ((1 : ℕ) * v) 0) Z (List.ofFn Y) := by
    rw [hZ, List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨by ring, (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by simp)⟩
  have hp := fun j => rel_homog.psum hY j
  have h : HasDerivAt (value c Z) (radial c (List.ofFn Y) - ((c.d : ℝ) - 1 - (c.d : ℕ)) * value c Z 0) 0 := by
    refine hor_radial (hp 4) (hor_radial (hp 3) (hor_radial (hp 2) fun a W => ?_)) c.C c.d
    simp only [pow_one_ring]
    exact (hasDerivAt_const (0 : ℝ) ((a : ℝ) * 1)).congr_deriv (by simp [ringOps])
  have e : ∀ t, value c Z t = value c (List.ofFn fun i => Y i + t * Y i) := fun t => by
    have h1 := value_map c (Pi.evalRingHom (fun _ : ℝ => ℝ) t) Z
    rw [hZ, List.map_ofFn] at h1
    exact h1
  have e0 : value c Z 0 = value c (List.ofFn Y) := by
    rw [e]
    congr 2
    funext i
    ring
  rw [e0] at h
  refine ((funext e : value c Z = _) ▸ h).congr_deriv ?_
  ring

/-! ## The potential -/

/-- `Y_i` -/
noncomputable def coord (c : Cert) (y : Fin 4 → ℝ) (i : Fin 4) : ℝ := (c.rd / c.rn : ℝ) * (4 * y i - ∑ j, y j)

/-- The potential of the certificate. -/
noncomputable def potential (c : Cert) (y : Fin 4 → ℝ) : ℝ := (2 ^ c.s)⁻¹ * value c (List.ofFn (coord c y))

theorem coord_line (c : Cert) (y v : Fin 4 → ℝ) (t : ℝ) (i : Fin 4) :
    coord c (y + t • v) i = coord c y i + t * coord c v i := by
  simp only [coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  ring

theorem coord_const (c : Cert) (y : Fin 4 → ℝ) (a : ℝ) : coord c (fun i => y i + a) = coord c y := funext fun i => by
  simp only [coord, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem contDiff_potential (c : Cert) : ContDiff ℝ 2 (potential c) := by
  have hrel : Rel (ringOps ((Fin 4 → ℝ) → ℝ)) (ringOps ((Fin 4 → ℝ) → ℝ)) fun _ φ _ => ContDiff ℝ 2 φ :=
    { zero := fun _ => contDiff_const
      one := contDiff_const
      add := fun h h' => h.add h'
      mul := fun h h' => h.mul h'
      smul := fun c _ _ _ h => contDiff_const.mul h }
  have h : ContDiff ℝ 2 (value c (List.ofFn fun i y => coord c y i)) :=
    hrel.poly (Y' := List.ofFn fun i y => coord c y i) (List.forall₂_same.2 fun φ hφ => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hφ
      simp only [coord]
      fun_prop) (g' := fun a W => (ringOps _).smul a (pow (ringOps _) 1 W))
      (fun a W => contDiff_const.mul (hrel.pow (x' := 1) contDiff_const W)) c.C c.d
  have e : potential c = fun y => (2 ^ c.s)⁻¹ * value c (List.ofFn fun i y => coord c y i) y := funext fun y => by
    have h1 := value_map c (Pi.evalRingHom (fun _ : Fin 4 → ℝ => ℝ) y) (List.ofFn fun i y => coord c y i)
    rw [List.map_ofFn] at h1
    exact congrArg _ h1.symm
  rw [e]
  exact contDiff_const.mul h

theorem hasDerivAt_ray (y v : Fin 4 → ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => y + t • v) v t :=
  (((hasDerivAt_id t).smul_const v).const_add y).congr_deriv (one_smul ℝ v)

/-- The first derivative along a line. -/
theorem fderiv_line (c : Cert) (y v : Fin 4 → ℝ) (t : ℝ) :
    fderiv ℝ (potential c) (y + t • v) v = (2 ^ c.s)⁻¹ * (line c (onLine (coord c y) (coord c v) t)).d := by
  have h1 := (((contDiff_potential c).differentiable (by norm_num)) (y + t • v)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ray y v t)
  have h2 := ((hasDerivAt_line c (coord c y) (coord c v)).1 t).const_mul ((2 : ℝ) ^ c.s)⁻¹
  refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => ?_))
  simp only [Function.comp_apply, potential]
  congr 3
  exact funext fun i => coord_line c y v t i

theorem fderiv_potential (c : Cert) (y v : Fin 4 → ℝ) :
    fderiv ℝ (potential c) y v = (2 ^ c.s)⁻¹ * (line c (onLine (coord c y) (coord c v) 0)).d := by
  simpa using fderiv_line c y v 0

/-- The second derivative. -/
theorem fderiv2_potential (c : Cert) (y v : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ (potential c)) y v v = (2 ^ c.s)⁻¹ * (line c (onLine (coord c y) (coord c v) 0)).e := by
  have hd : Differentiable ℝ (fderiv ℝ (potential c)) :=
    ((contDiff_potential c).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 := (hd (y + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_ray y v 0)
  have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have h3 := ((hasDerivAt_line c (coord c y) (coord c v)).2 0).const_mul ((2 : ℝ) ^ c.s)⁻¹
  have h4 := h2.unique (h3.congr_of_eventuallyEq (.of_forall fun t => fderiv_line c y v t))
  simpa using h4

/-- Euler's identity. -/
theorem fderiv_self_sub (c : Cert) (y : Fin 4 → ℝ) :
    fderiv ℝ (potential c) y y - potential c y = (2 ^ c.s)⁻¹ * radial c (List.ofFn (coord c y)) := by
  have h1 := (((contDiff_potential c).differentiable (by norm_num)) (y + (0 : ℝ) • y)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_ray y y 0)
  have h2 := (hasDerivAt_radial c (coord c y)).const_mul ((2 : ℝ) ^ c.s)⁻¹
  have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [Function.comp_apply, potential]
    congr 3
    exact funext fun i => coord_line c y y t i))
  rw [zero_smul, add_zero] at h3
  rw [h3, potential]
  ring

end HorizonPrices.Four
