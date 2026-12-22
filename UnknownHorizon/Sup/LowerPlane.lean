/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.Lower.Game
public import UnknownHorizon.Lower.Potential
public import UnknownHorizon.Price
public import UnknownHorizon.Sup.Lam

@[expose] public section

/-!
# The lower bound for the plane: `C(X) ≥ λ(1)`

The point is `P f₁ + Q f₂`, with norm
`|P| + |Q|`; the adversary moves the coordinate of smaller absolute value. Let `S₁ = P + Q`,
`S₂ = P - Q`. For `l` slightly above `1`, `ψ = - log W (G(l S₁, W) + G(l S₂, W))` is nonnegative,
above its mean, and larger than any multiple of `√W` before the exit `|P| + |Q| ≥ b √W`. So the
constant `(b - C) √W₀`, below the value at the exit, is below the value at the start.
-/

open Real Filter

namespace UnknownHorizon

/-! ## One step of the potential with `l > 1` -/

/-- The change of clock from `σ²` to `τ²`. -/
theorem pot_time {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (s : ℝ) :
    σ * m (s / σ) - (τ - σ) * exp ((s / σ) ^ 2 / 2) ≤ τ * m (s / τ) := by
  have h6 := mul_le_mul_of_nonneg_left
    (tangent_le hasDerivAt_m strictMono_expInt.monotone (s / σ) (s / τ)) hτ.le
  set y := s / σ with hy
  have e3 : τ * (s / τ) = σ * y := by rw [hy]; field_simp
  have e5 : τ * (m y + expInt y * (s / τ - y))
      = τ * m y + expInt y * (τ * (s / τ)) - τ * (expInt y * y) := by ring
  rw [e5, e3] at h6
  have e6 : τ * m y + expInt y * (σ * y) - τ * (expInt y * y)
      = σ * m y - (τ - σ) * exp (y ^ 2 / 2) := by
    rw [m]; ring
  linarith

/-- The two moves at a fixed clock `τ²`. -/
theorem pot_space {l τ : ℝ} (hl : 0 < l) (hτ : 0 < τ) (s : ℝ) :
    τ * m (l * s / τ) + l ^ 2 * exp ((l * s / τ) ^ 2 / 2) / τ / 2
      ≤ (τ * m (l * (s + 1) / τ) + τ * m (l * (s - 1) / τ)) / 2 := by
  have h1 := m_second_diff (l * s / τ) (h := l / τ) (by positivity)
  have e1 : l * (s + 1) / τ = l * s / τ + l / τ := by ring
  have e2 : l * (s - 1) / τ = l * s / τ - l / τ := by ring
  rw [e1, e2]
  have h3 := mul_le_mul_of_nonneg_left h1 hτ.le
  have h4 : τ * ((l / τ) ^ 2 * exp ((l * s / τ) ^ 2 / 2))
      = l ^ 2 * exp ((l * s / τ) ^ 2 / 2) / τ := by field_simp
  linarith

theorem exp_sq_div_le {s w : ℝ} (hw : 0 < w) (hs : s ^ 2 ≤ 4 * w) :
    exp ((s / √w) ^ 2 / 2) * (1 - 2 / (w + 1)) ≤ exp ((s / √(w + 1)) ^ 2 / 2) := by
  have hw1 : 0 < w + 1 := by linarith
  rw [div_pow, div_pow, sq_sqrt hw.le, sq_sqrt hw1.le]
  have e7 : s ^ 2 / (w + 1) / 2 = s ^ 2 / w / 2 + -(s ^ 2 / (2 * w * (w + 1))) := by
    field_simp
    ring
  rw [e7, exp_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_one_le_exp _)) (exp_pos _).le
  have h9 : s ^ 2 / (2 * w * (w + 1)) ≤ 2 / (w + 1) := by
    rw [div_le_div_iff₀ (by positivity) hw1]
    have := mul_le_mul_of_nonneg_right hs hw1.le
    linarith
  linarith

theorem one_sub_div_sqrt_le {w : ℝ} (hw : 0 < w) :
    (1 - 1 / (w + 1)) / √w ≤ 1 / √(w + 1) := by
  have hw1 : 0 < w + 1 := by linarith
  have hσ : 0 < √w := sqrt_pos.2 hw
  have hτ : 0 < √(w + 1) := sqrt_pos.2 hw1
  have e1 : (1 - 1 / (w + 1)) / √w = √w / √(w + 1) * (1 / √(w + 1)) := by
    have h1 : 1 - 1 / (w + 1) = √w ^ 2 / √(w + 1) ^ 2 := by
      rw [sq_sqrt hw.le, sq_sqrt hw1.le]; field_simp; ring
    rw [h1]
    field_simp
  rw [e1]
  exact mul_le_of_le_one_left (by positivity)
    ((div_le_one hτ).2 (sqrt_le_sqrt (by linarith)))

/-- The algebra of `pot_step_margin`: `q = l² - 1`, `z = 1 / (w + 1)`. -/
theorem margin_core {l σ τ e e' z : ℝ} (hl : 1 < l) (hσ : 0 < σ) (_hτ : 0 < τ) (he : 1 ≤ e)
    (hz : 0 ≤ z) (hz6 : 6 * l ^ 2 * z ≤ l ^ 2 - 1) (h1 : e * (1 - 2 * z) ≤ e')
    (h2 : (1 - z) / σ ≤ 1 / τ) :
    (1 + (l ^ 2 - 1) / 2) * e / σ ≤ l ^ 2 * e' / τ := by
  have hz1 : 6 * z ≤ 1 := by nlinarith [mul_nonneg hz (by nlinarith : 0 ≤ l ^ 2 - 1)]
  have g2 : 0 ≤ 1 - z := by linarith
  have g0 : 0 ≤ e' := le_trans (mul_nonneg (by linarith) (by linarith)) h1
  have g3 : 0 ≤ 1 - 2 * z := by linarith
  have g4 : 1 + (l ^ 2 - 1) / 2 ≤ l ^ 2 * ((1 - 2 * z) * (1 - z)) := by
    have : (1 - 2 * z) * (1 - z) = 1 - 3 * z + 2 * z ^ 2 := by ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg l) (sq_nonneg z)]
  calc (1 + (l ^ 2 - 1) / 2) * e / σ
      ≤ l ^ 2 * ((1 - 2 * z) * (1 - z)) * e / σ := by gcongr
    _ = l ^ 2 * (e * (1 - 2 * z)) * ((1 - z) / σ) := by ring
    _ ≤ l ^ 2 * e' * (1 / τ) := by gcongr
    _ = l ^ 2 * e' / τ := by ring

/-- For `l > 1` the potential `G(l s, w)` is below its mean with a margin of order `1/√w`. -/
theorem pot_step_margin {l : ℝ} (hl : 1 < l) {s w : ℝ} (hw : 6 * l ^ 2 / (l ^ 2 - 1) ≤ w)
    (hs : (l * s) ^ 2 ≤ 4 * w) :
    pot (l * s) w + (l ^ 2 - 1) / (4 * √w)
      ≤ (pot (l * (s + 1)) (w + 1) + pot (l * (s - 1)) (w + 1)) / 2 := by
  have hl2 : 0 < l ^ 2 - 1 := by nlinarith
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hw1 : 0 < w + 1 := by linarith
  have hσ : 0 < √w := sqrt_pos.2 hw0
  have hτ : 0 < √(w + 1) := sqrt_pos.2 hw1
  have h1 := pot_space (by linarith : 0 < l) hτ s
  have h2 := pot_time hσ hτ (l * s)
  have he : 1 ≤ exp ((l * s / √w) ^ 2 / 2) := one_le_exp (by positivity)
  have hz6 : 6 * l ^ 2 * (1 / (w + 1)) ≤ l ^ 2 - 1 := by
    rw [mul_one_div, div_le_iff₀ hw1]
    rw [div_le_iff₀ hl2] at hw
    linarith
  have h3 := margin_core (e' := exp ((l * s / √(w + 1)) ^ 2 / 2)) hl hσ hτ he (by positivity) hz6
    (by rw [mul_one_div]; exact exp_sq_div_le hw0 hs) (one_sub_div_sqrt_le hw0)
  have h4 : √(w + 1) - √w ≤ 1 / (2 * √w) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt hw0.le, sq_sqrt hw1.le, sq_nonneg (√(w + 1) - √w)]
  simp only [pot]
  set σ := √w
  set τ := √(w + 1)
  set e := exp ((l * s / σ) ^ 2 / 2)
  have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ e)
  have e12 : (1 + (l ^ 2 - 1) / 2) * e / σ = 2 * (1 / (2 * σ) * e) + 2 * ((l ^ 2 - 1) / (4 * σ) * e) := by
    field_simp
    ring
  have h6 : (l ^ 2 - 1) / (4 * σ) * 1 ≤ (l ^ 2 - 1) / (4 * σ) * e :=
    mul_le_mul_of_nonneg_left he (by positivity)
  linarith

/-! ## Comparison with a constant -/

/-- A constant `κ` below `v` at the exits of `D` is below `v`, if `v` is above its mean on `D` and some
nonnegative `ψ` above its mean outgrows `κ - v`. `s₁`, `s₂` are the two moves, `n` the clock, `R` an
invariant. -/
theorem le_of_exit {σ : Type*} {s₁ s₂ : σ → σ} {n : σ → ℕ} {v ψ : σ → ℝ} {D R : σ → Prop} {κ : ℝ}
    (hn : ∀ x, n (s₁ x) = n x + 1 ∧ n (s₂ x) = n x + 1)
    (hR : ∀ x, R x → D x → R (s₁ x) ∧ R (s₂ x))
    (hv : ∀ x, R x → D x → (v (s₁ x) + v (s₂ x)) / 2 ≤ v x)
    (hψ : ∀ x, R x → D x → (ψ (s₁ x) + ψ (s₂ x)) / 2 ≤ ψ x)
    (hb : ∀ x, R x → ¬ D x → κ ≤ v x ∧ 0 ≤ ψ x)
    (hg : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ x, N ≤ n x → R x → D x → κ - η * ψ x ≤ v x)
    {x : σ} (h : R x) : κ ≤ v x := by
  have key : ∀ η : ℝ, 0 < η → κ - η * ψ x ≤ v x := by
    intro η hη
    obtain ⟨N, hN⟩ := hg η hη
    have exit : ∀ x, R x → ¬ D x → κ - η * ψ x ≤ v x := fun x hr hd => by
      obtain ⟨h1, h2⟩ := hb x hr hd
      linarith [mul_nonneg hη.le h2]
    have main : ∀ j : ℕ, ∀ x, R x → N ≤ n x + j → κ - η * ψ x ≤ v x := by
      intro j
      induction j with
      | zero =>
        intro x hr hj
        by_cases hd : D x
        · exact hN x hj hr hd
        · exact exit x hr hd
      | succ j ih =>
        intro x hr hj
        by_cases hd : D x
        · obtain ⟨r1, r2⟩ := hR x hr hd
          obtain ⟨n1, n2⟩ := hn x
          have i1 := ih _ r1 (by omega)
          have i2 := ih _ r2 (by omega)
          have h1 := hv x hr hd
          have h3 := mul_le_mul_of_nonneg_left (hψ x hr hd) hη.le
          linarith
        · exact exit x hr hd
    exact main N x h (by omega)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := key (ε / (|ψ x| + 1)) (by positivity)
  have h2 : ε / (|ψ x| + 1) * ψ x ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (ψ x)]) hε.le
  linarith

/-! ## The supermartingale `ψ` -/

theorem neg_sqrt_le_pot (s : ℝ) (w : ℝ) : -√w ≤ pot s w := by
  have h1 : -1 ≤ m (s / √w) := by
    have := neg_one_add_le_m (s / √w)
    have := sq_nonneg (s / √w)
    linarith
  have := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg w)
  rw [pot]
  linarith

/-- `- log w (G(l s₁, w) + G(l s₂, w))` is above its mean after one step. -/
theorem log_pot_step {l : ℝ} (hl : 1 < l) {s₁ s₂ w : ℝ} (hw : 6 * l ^ 2 / (l ^ 2 - 1) ≤ w)
    (hw1 : 1 ≤ w) (hlog : 4 / (l ^ 2 - 1) ≤ log w) (h1 : (l * s₁) ^ 2 ≤ 4 * w)
    (h2 : (l * s₂) ^ 2 ≤ 4 * w) (hZ : pot (l * s₁) w + pot (l * s₂) w ≤ 0) :
    -(log (w + 1) * ((pot (l * (s₁ + 1)) (w + 1) + pot (l * (s₁ - 1)) (w + 1)) / 2
      + (pot (l * (s₂ + 1)) (w + 1) + pot (l * (s₂ - 1)) (w + 1)) / 2))
      ≤ -(log w * (pot (l * s₁) w + pot (l * s₂) w)) := by
  have hl2 : 0 < l ^ 2 - 1 := by nlinarith
  have hw0 : 0 < w := by linarith
  have hσ0 : 0 < √w := sqrt_pos.2 hw0
  have g1 := pot_step_margin hl hw h1
  have g2 := pot_step_margin hl hw h2
  set A := (pot (l * (s₁ + 1)) (w + 1) + pot (l * (s₁ - 1)) (w + 1)) / 2
      + (pot (l * (s₂ + 1)) (w + 1) + pot (l * (s₂ - 1)) (w + 1)) / 2 with hA
  set Z := -(pot (l * s₁) w + pot (l * s₂) w) with hZd
  have hZ0 : 0 ≤ Z := by linarith
  have hZ1 : Z ≤ 2 * √w := by
    have := neg_sqrt_le_pot (l * s₁) w
    have := neg_sqrt_le_pot (l * s₂) w
    linarith
  set q := (l ^ 2 - 1) / (4 * √w) with hq
  have hq0 : 0 < q := by positivity
  have hA' : -A ≤ Z - 2 * q := by linarith
  have hlw : 0 ≤ log w := log_nonneg hw1
  have hlw' : 0 ≤ log (w + 1) := log_nonneg (by linarith)
  have e1 : -(log w * (pot (l * s₁) w + pot (l * s₂) w)) = log w * Z := by rw [hZd]; ring
  rw [e1]
  rcases le_or_gt (-A) 0 with hneg | hpos
  · have := mul_nonneg hlw' (neg_nonneg.2 hneg)
    have := mul_nonneg hlw hZ0
    linarith
  · have h3 : log (w + 1) ≤ log w + 1 / w := by
      have h4 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < w + 1) hw0)
      rw [log_div (by linarith) hw0.ne'] at h4
      have : (w + 1) / w - 1 = 1 / w := by field_simp; ring
      linarith
    have h5 : log (w + 1) * -A ≤ (log w + 1 / w) * (Z - 2 * q) :=
      mul_le_mul h3 hA' hpos.le (by positivity)
    have h6 : 1 / w * Z ≤ 2 / √w := by
      have h7 := mul_le_mul_of_nonneg_left hZ1 (by positivity : 0 ≤ 1 / w)
      have e2 : 1 / w * (2 * √w) = 2 / √w := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hw0.ne' hσ0.ne', mul_assoc,
          mul_self_sqrt hw0.le]
      linarith
    have h8 : 2 / √w ≤ log w * (2 * q) := by
      have h9 := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ 2 * q)
      have e3 : 4 / (l ^ 2 - 1) * (2 * q) = 2 / √w := by rw [hq]; field_simp
      linarith
    have h10 : 0 ≤ 1 / w * (2 * q) := by positivity
    linarith

/-! ## The walk -/

/-- The state `(P, Q, n)`. -/
abbrev Plane := ℤ × ℤ × ℕ

/-- The coordinate of smaller absolute value moves by `e`. -/
def move (e : ℤ) (x : Plane) : Plane :=
  if |x.1| ≤ |x.2.1| then (x.1 + e, x.2.1, x.2.2 + 1) else (x.1, x.2.1 + e, x.2.2 + 1)

theorem move_bound {p q e : ℤ} (h : |p| ≤ |q|) (he : |e| = 1) :
    2 * |p + e| ≤ 2 * |q| ∨ 2 * |p + e| ≤ |p| + |q| + 2 := by
  have := abs_add_le p e
  rcases h.lt_or_eq with h1 | h1
  · left; omega
  · right; omega

theorem abs_add_abs_sub_le {p q B : ℝ} (hp : 2 * |p| ≤ B) (hq : 2 * |q| ≤ B) :
    |p + q| + |p - q| ≤ B := by
  rcases abs_cases (p + q) with h1 | h1 <;> rcases abs_cases (p - q) with h2 | h2 <;>
    linarith [le_abs_self p, le_abs_self q, neg_abs_le p, neg_abs_le q]

/-- No value function with `C < λ(1)` when the norm of `a u + b u'` is `|a| + |b|` for integers `a`, `b`. -/
theorem IsValue.false_of_plane {Y : Type*} [NormedAddCommGroup Y] {C K : ℝ}
    {v : Y → ℝ → ℝ} (hv : IsValue C K v) {u u' : Y}
    (hu : ∀ a b : ℤ, ‖a • u + b • u'‖ = |(a : ℝ)| + |(b : ℝ)|) (hC0 : 0 ≤ C) (hC : C < lam 1) : False := by
  -- `C < b < b₁ < r < λ(1)`, `l b₁ = r`
  set b := (C + lam 1) / 2 with hb
  have hbC : C < b := by linarith
  have hbL : b < lam 1 := by linarith
  have hb0 : 0 < b := by linarith
  set r := (b + lam 1) / 2 with hr
  have hrL : r < lam 1 := by linarith
  have hbr : b < r := by linarith
  have hr0 : 0 < r := by linarith
  have hr2 : r ≤ 2 := by linarith [lam_one_lt_two]
  set b₁ := (b + r) / 2 with hb₁
  have hb₁0 : 0 < b₁ := by linarith
  set l := r / b₁ with hl
  have hl1 : 1 < l := (one_lt_div hb₁0).2 (by linarith)
  have hlb : l * b₁ = r := div_mul_cancel₀ _ hb₁0.ne'
  have hl2 : 0 < l ^ 2 - 1 := by nlinarith
  have hc0 : 0 < 1 - m r := by
    have := (lt_lam_iff (by norm_num : (-1 : ℝ) < 1) hr0.le).1 hrL
    linarith
  -- the initial clock
  obtain ⟨W₀, hW1, hW2, hW3, hW4, hW5⟩ : ∃ W₀ : ℝ, 1 ≤ W₀ ∧ 6 * l ^ 2 / (l ^ 2 - 1) ≤ W₀ ∧
      4 / (l ^ 2 - 1) ≤ log W₀ ∧ 2 / (b₁ - b) ≤ √W₀ ∧ (K + 1) / (b - C) ≤ √W₀ := by
    have h := (eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (6 * l ^ 2 / (l ^ 2 - 1))).and
      ((tendsto_log_atTop.eventually_ge_atTop (4 / (l ^ 2 - 1))).and
        ((tendsto_sqrt_atTop.eventually_ge_atTop (2 / (b₁ - b))).and
          (tendsto_sqrt_atTop.eventually_ge_atTop ((K + 1) / (b - C))))))
    exact h.exists
  set κ := (b - C) * √W₀ with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (by linarith) (sqrt_nonneg _)
  have hκK : K < κ := by
    rw [div_le_iff₀ (by linarith)] at hW5
    linarith
  set W : Plane → ℝ := fun x => W₀ + x.2.2 with hWd
  have hWW : ∀ x, W₀ ≤ W x := fun x => by
    have : (0 : ℝ) ≤ (x.2.2 : ℝ) := Nat.cast_nonneg _
    simp only [hWd]; linarith
  have hσ1 : ∀ x, 1 ≤ √(W x) := fun x => one_le_sqrt.2 (hW1.trans (hWW x))
  -- the invariant, the domain and what they give
  set R : Plane → Prop := fun x =>
    2 * |(x.1 : ℝ)| ≤ b * √(W x) + 2 ∧ 2 * |(x.2.1 : ℝ)| ≤ b * √(W x) + 2 with hRd
  set D : Plane → Prop := fun x => |(x.1 : ℝ)| + |(x.2.1 : ℝ)| < b * √(W x) with hDd
  have hsum : ∀ x, R x → |l * ((x.1 : ℝ) + x.2.1) / √(W x)| + |l * ((x.1 : ℝ) - x.2.1) / √(W x)|
      ≤ r := by
    intro x hx
    have hσ : 0 < √(W x) := by linarith [hσ1 x]
    have h1 := abs_add_abs_sub_le hx.1 hx.2
    have h2 : 2 ≤ (b₁ - b) * √(W x) := by
      have h3 := hW4.trans (sqrt_le_sqrt (hWW x))
      rw [div_le_iff₀ (by linarith)] at h3
      linarith
    have h3 : 0 < l := by linarith
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos h3, abs_of_pos hσ, ← add_div, ← mul_add,
      div_le_iff₀ hσ, ← hlb, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) h3.le
  have hsq : ∀ x, ∀ s : ℝ, |l * s / √(W x)| ≤ r → (l * s) ^ 2 ≤ 4 * W x := by
    intro x s hs
    have hσ : 0 < √(W x) := by linarith [hσ1 x]
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ] at hs
    have h1 : |l * s| ≤ 2 * √(W x) := hs.trans (mul_le_mul_of_nonneg_right hr2 hσ.le)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow 2 (√(W x)) 2, sq_sqrt (by linarith [hWW x])] at h2
    linarith
  have hZ : ∀ x, R x → pot (l * ((x.1 : ℝ) + x.2.1)) (W x) + pot (l * ((x.1 : ℝ) - x.2.1)) (W x)
      ≤ -((1 - m r) * √(W x)) := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (m_add_le hr0 (hsum x hx)) (sqrt_nonneg (W x))
    simp only [pot]
    linarith
  set ψ : Plane → ℝ := fun x => -(log (W x) *
    (pot (l * ((x.1 : ℝ) + x.2.1)) (W x) + pot (l * ((x.1 : ℝ) - x.2.1)) (W x))) with hψd
  have hψ1 : ∀ x, R x → log (W x) * ((1 - m r) * √(W x)) ≤ ψ x := fun x hx => by
    have h1 := mul_le_mul_of_nonneg_left (hZ x hx) (log_nonneg (hW1.trans (hWW x)))
    simp only [hψd]
    linarith
  have hu1 : ‖u‖ = 1 := by simpa using hu 1 0
  have hu2 : ‖u'‖ = 1 := by simpa using hu 0 1
  have hWm : ∀ e x, W (move e x) = W x + 1 := fun e x => by
    simp only [hWd, move]
    split_ifs <;> push_cast <;> ring
  have hσm : ∀ e x, b * √(W x) ≤ b * √(W (move e x)) := fun e x => by
    rw [hWm]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hb0.le
  have key : κ ≤ v ((0 : ℤ) • u + (0 : ℤ) • u') (W (0, 0, 0)) := by
    refine le_of_exit (s₁ := move 1) (s₂ := move (-1)) (n := fun x => x.2.2)
      (v := fun x => v (x.1 • u + x.2.1 • u') (W x)) (ψ := ψ) (D := D) (R := R)
      (x := (0, 0, 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x
      constructor <;> (simp only [move]; split_ifs <;> rfl)
    · -- the invariant
      have main : ∀ e : ℤ, |e| = 1 → ∀ x, R x → D x → R (move e x) := by
        intro e he x hx hd
        have h1 := hσm e x
        have gen : ∀ p q : ℤ, |p| ≤ |q| → 2 * |(q : ℝ)| ≤ b * √(W x) + 2 →
            |(p : ℝ)| + |(q : ℝ)| < b * √(W x) → 2 * |((p + e : ℤ) : ℝ)| ≤ b * √(W x) + 2 := by
          intro p q hpq h2 h3
          rcases move_bound hpq he with h4 | h4
          · have h5 : 2 * |((p + e : ℤ) : ℝ)| ≤ 2 * |(q : ℝ)| := by exact_mod_cast h4
            linarith
          · have h5 : 2 * |((p + e : ℤ) : ℝ)| ≤ |(p : ℝ)| + |(q : ℝ)| + 2 := by exact_mod_cast h4
            linarith
        by_cases hc : |x.1| ≤ |x.2.1|
        · have h2 := gen _ _ hc hx.2 hd
          have e1 : move e x = (x.1 + e, x.2.1, x.2.2 + 1) := by rw [move, ite_eq_left hc]
          refine ⟨?_, ?_⟩
          · refine le_trans ?_ (add_le_add_left h1 2)
            rw [e1]; exact h2
          · refine le_trans ?_ (add_le_add_left h1 2)
            rw [e1]; exact hx.2
        · have h2 := gen _ _ (not_le.1 hc).le hx.1 (by rw [add_comm]; exact hd)
          have e1 : move e x = (x.1, x.2.1 + e, x.2.2 + 1) := by rw [move, ite_eq_right hc]
          refine ⟨?_, ?_⟩
          · refine le_trans ?_ (add_le_add_left h1 2)
            rw [e1]; exact hx.1
          · refine le_trans ?_ (add_le_add_left h1 2)
            rw [e1]; exact h2
      exact fun x hx hd => ⟨main 1 (by simp) x hx hd, main (-1) (by simp) x hx hd⟩
    · -- the value is above its mean
      intro x _ _
      have hW0 : 0 ≤ W x := by linarith [hWW x]
      simp only [hWm]
      by_cases hc : |x.1| ≤ |x.2.1|
      · have h1 := hv.step (x.1 • u + x.2.1 • u') (W x) u hW0 hu1
        simp only [move, ite_eq_left hc]
        have e1 : (x.1 + 1) • u + x.2.1 • u'
            = x.1 • u + x.2.1 • u' + u := by module
        have e2 : (x.1 + -1) • u + x.2.1 • u'
            = x.1 • u + x.2.1 • u' - u := by module
        rw [e1, e2]
        exact h1
      · have h1 := hv.step (x.1 • u + x.2.1 • u') (W x) u' hW0 hu2
        simp only [move, ite_eq_right hc]
        have e1 : x.1 • u + (x.2.1 + 1) • u'
            = x.1 • u + x.2.1 • u' + u' := by module
        have e2 : x.1 • u + (x.2.1 + -1) • u'
            = x.1 • u + x.2.1 • u' - u' := by module
        rw [e1, e2]
        exact h1
    · -- `ψ` is above its mean
      intro x hx _
      have hs := hsum x hx
      have h1 := hsq x ((x.1 : ℝ) + x.2.1) (by linarith [abs_nonneg (l * ((x.1 : ℝ) - x.2.1) / √(W x))])
      have h2 := hsq x ((x.1 : ℝ) - x.2.1) (by linarith [abs_nonneg (l * ((x.1 : ℝ) + x.2.1) / √(W x))])
      have h3 := hZ x hx
      have h4 : 0 ≤ (1 - m r) * √(W x) := mul_nonneg hc0.le (sqrt_nonneg _)
      have h5 := log_pot_step hl1 (hW2.trans (hWW x)) (hW1.trans (hWW x))
        (hW3.trans (log_le_log (by linarith) (hWW x))) h1 h2 (by linarith)
      refine le_trans (le_of_eq ?_) h5
      simp only [hψd, hWm]
      by_cases hc : |x.1| ≤ |x.2.1|
      · simp only [move, ite_eq_left hc]
        push_cast
        rw [show (x.1 : ℝ) + 1 + x.2.1 = x.1 + x.2.1 + 1 by ring,
          show (x.1 : ℝ) + 1 - x.2.1 = x.1 - x.2.1 + 1 by ring,
          show (x.1 : ℝ) + -1 + x.2.1 = x.1 + x.2.1 - 1 by ring,
          show (x.1 : ℝ) + -1 - x.2.1 = x.1 - x.2.1 - 1 by ring]
        ring
      · simp only [move, ite_eq_right hc]
        push_cast
        rw [show (x.1 : ℝ) + (x.2.1 + 1) = x.1 + x.2.1 + 1 by ring,
          show (x.1 : ℝ) - (x.2.1 + 1) = x.1 - x.2.1 - 1 by ring,
          show (x.1 : ℝ) + (x.2.1 + -1) = x.1 + x.2.1 - 1 by ring,
          show (x.1 : ℝ) - (x.2.1 + -1) = x.1 - x.2.1 + 1 by ring]
        ring
    · -- the exits
      intro x hx hd
      constructor
      · have h1 := hv.low (x.1 • u + x.2.1 • u') (W x) (by linarith [hWW x])
        rw [hu] at h1
        have h2 : b * √(W x) ≤ |(x.1 : ℝ)| + |(x.2.1 : ℝ)| := not_lt.1 hd
        have h3 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hWW x)) (by linarith : 0 ≤ b - C)
        linarith
      · refine le_trans ?_ (hψ1 x hx)
        exact mul_nonneg (log_nonneg (hW1.trans (hWW x))) (mul_nonneg hc0.le (sqrt_nonneg _))
    · -- the growth of `ψ`
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_ge (exp ((κ + C) / (η * (1 - m r))))
      refine ⟨N, fun x hn hx _ => ?_⟩
      have hn' : (N : ℝ) ≤ x.2.2 := by exact_mod_cast hn
      have h1 : (κ + C) / (η * (1 - m r)) ≤ log (W x) := by
        rw [le_log_iff_exp_le (by linarith [hWW x])]
        simp only [hWd]
        linarith
      rw [div_le_iff₀ (mul_pos hη hc0)] at h1
      have h2 := hv.low (x.1 • u + x.2.1 • u') (W x) (by linarith [hWW x])
      have h3 := mul_le_mul_of_nonneg_left (hψ1 x hx) hη.le
      have h4 := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (W x))
      have h5 := mul_le_mul_of_nonneg_left (hσ1 x) hκ0
      have h6 := norm_nonneg (x.1 • u + x.2.1 • u')
      linarith
    · -- the start
      have h1 : 0 ≤ b * √(W (0, 0, 0)) := mul_nonneg hb0.le (sqrt_nonneg _)
      constructor <;> simp only [Int.cast_zero, abs_zero, mul_zero] <;> linarith
  have h1 := hv.le (W (0, 0, 0)) (by linarith [hWW (0, 0, 0)])
  simp only [zero_smul, add_zero] at key
  linarith

/-! ## From the value function to the price -/

section Price

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem lam_one_le_of_achieves (f₁ f₂ : StrongDual ℝ X)
    (hf : ∀ a b : ℝ, ‖a • f₁ + b • f₂‖ = |a| + |b|) {C : ℝ} (hC : Achieves X C) : lam 1 ≤ C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, r, hr, hR⟩ := hC
  set C' := (max C 0 + lam 1) / 2 with hC'
  have hC1 : max C 0 < lam 1 := max_lt hlt lam_one_pos
  have hC2 : max C 0 < C' := by linarith
  have hC3 : 0 ≤ C' := by linarith [le_max_right C 0]
  -- a constant in place of `r`
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ T : ℕ, C * √T + r T ≤ C' * √T + K := by
    have h1 := hr.bound (sub_pos.2 hC2)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine ⟨∑ T ∈ Finset.range N, |r T|, fun T => ?_⟩
    have hs : 0 ≤ √(T : ℝ) := sqrt_nonneg _
    have h3 : C * √(T : ℝ) ≤ max C 0 * √(T : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hs
    rcases lt_or_ge T N with hT | hT
    · have h2 := Finset.single_le_sum (f := fun T => |r T|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hT)
      have h4 := le_abs_self (r T)
      have h5 := mul_le_mul_of_nonneg_right hC2.le hs
      linarith
    · have h2 := hN T hT
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hs] at h2
      have h4 := le_abs_self (r T)
      have h5 : 0 ≤ ∑ T ∈ Finset.range N, |r T| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  have hF : Causal fun t (g : ℕ → StrongDual ℝ X) y => y (x t fun i => g i) :=
    ⟨fun t g g' h => by
      have : (fun i : Fin t => g i) = fun i : Fin t => g' i := funext fun i => h i i.2
      rw [this], fun t g y => rfl, fun t g y hy => by
        refine (y.le_opNorm _).trans ?_
        rw [hy, one_mul]
        exact hx t _⟩
  have hf1 : ‖f₁‖ = 1 := by simpa using hf 1 0
  have hf' : ∀ a b : ℤ, ‖a • f₁ + b • f₂‖ = |(a : ℝ)| + |(b : ℝ)| := fun a b => by
    rw [← Int.cast_smul_eq_zsmul ℝ a f₁, ← Int.cast_smul_eq_zsmul ℝ b f₂]
    exact hf a b
  refine (isValue_value (C := C') (K := K) fun W a hW ha => ?_).false_of_plane hf' hC3 (by linarith)
  obtain ⟨T, g, hg, h1⟩ := ha.exists_losses hf1 _ hF
  rw [zero_add] at h1
  have h2 := (hR g (fun t => (hg t).le) T).trans (hK T)
  have h3 : C' * √(T : ℝ) ≤ C' * √(W + T) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hC3
  simp only [paid, regret] at h1 h2
  linarith

/-- The price is at least `λ(1)` as soon as the dual
contains the plane, spanned by `f₁` and `f₂` with `‖a f₁ + b f₂‖ = |a| + |b|`. -/
theorem lam_one_le_price (f₁ f₂ : StrongDual ℝ X)
    (hf : ∀ a b : ℝ, ‖a • f₁ + b • f₂‖ = |a| + |b|) : (lam 1 : EReal) ≤ price X :=
  le_price fun _ hC => lam_one_le_of_achieves X f₁ f₂ hf hC

end Price

end UnknownHorizon
