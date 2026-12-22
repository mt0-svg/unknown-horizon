/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import UnknownHorizon.General.Average

@[expose] public section

/-!
# The learner of the martingale theorem

`K` is convex, `x₀ ∈ K`, `H(S) = S(x₀) - inf_K S` and `C` bounds the trees. In every
state some point of `K` has a cost that stays below the change of the averaged value (`touches_avg`); one round then
costs little (`avg_round`). The grid is refined at each round, and the mean is taken over a time `(1 + V_t)^(3/4)`.
-/

open Real Finset

namespace UnknownHorizon

variable {G E : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup E] [Module ℝ E]
  {B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E} {x₀ : E}

/-- `F` is above some affine function of slope `x₀ - x`, `x ∈ K`, that touches it at `S` up to any `ζ > 0`. -/
def Touches (B : G →ₗ[ℝ] E →ₗ[ℝ] ℝ) (K : Set E) (x₀ : E) (F : G → ℝ) (S : G) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ x ∈ K, ∀ g : G, F S - ζ - (B g x - B g x₀) ≤ F (S + g)

theorem touches_gain (hx₀ : x₀ ∈ K) (hb : BoundedOn B K) (a : ℝ) (S : G) :
    Touches B K x₀ (fun Z => bodyGain B K x₀ Z - a) S := fun ζ hζ => by
  have : Nonempty K := ⟨x₀, hx₀⟩
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (show (⨅ x : K, B S x) < infOn B K S + ζ by
    rw [infOn]; linarith)
  refine ⟨x, x.2, fun g => ?_⟩
  have h1 := infOn_le hb x.2 (S + g)
  simp only [bodyGain, map_add, LinearMap.add_apply] at h1 ⊢
  linarith

theorem touches_mean (hc : Convex ℝ K) (hx₀ : x₀ ∈ K) (hb : BoundedOn B K) (N : G → ℝ) (C : ℝ) (t : FairTree G) (S : G)
    (W : ℝ) : Touches B K x₀ (fun Z => t.mean N (fun Z τ => bodyGain B K x₀ Z - C * √τ) Z W) S := by
  induction t generalizing S W with
  | leaf => exact touches_gain hx₀ hb _ S
  | node y p q ihp ihq =>
    intro ζ hζ
    obtain ⟨x, hx, h1⟩ := ihp (S + y) (W + N y ^ 2) ζ hζ
    obtain ⟨x', hx', h2⟩ := ihq (S - y) (W + N y ^ 2) ζ hζ
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x', hc hx hx' (by norm_num) (by norm_num) (by norm_num), fun g => ?_⟩
    have h1 := h1 g
    have h2 := h2 g
    rw [add_right_comm] at h1
    rw [sub_add_eq_add_sub] at h2
    simp only [FairTree.mean_node, map_add, map_smul, smul_eq_mul]
    linarith

section

variable {C : ℝ} (hc : Convex ℝ K) (hx₀ : x₀ ∈ K) (hb : BoundedOn B K) (hC : 0 ≤ C)
  (hT : TreeBound (bodyGain B K x₀) (halfRange B K) C)
include hc hx₀ hb hC hT

theorem touches_homValue (S : G) {W : ℝ} (hW : 0 ≤ W) :
    Touches B K x₀ (fun Z => homValue (bodyGain B K x₀) (halfRange B K) C Z W) S := fun ζ hζ => by
  have hG := gain_body hb hx₀
  obtain ⟨a, ⟨t, ht, rfl⟩, h1⟩ := exists_lt_of_lt_csSup
    (s := {a | ∃ t : FairTree G, t.All (fun _ => True) ∧
      t.mean (halfRange B K) (fun Z τ => bodyGain B K x₀ Z - C * √τ) S W = a})
    ⟨_, .leaf, trivial, rfl⟩
    (show homValue (bodyGain B K x₀) (halfRange B K) C S W - ζ / 2 < _ from sub_lt_self _ (half_pos hζ))
  obtain ⟨x, hx, h2⟩ := touches_mean hc hx₀ hb (halfRange B K) C t S W (ζ / 2) (half_pos hζ)
  refine ⟨x, hx, fun g => ?_⟩
  have h3 := h2 g
  have h4 := mean_le_treeValue hG (homBound hC hT) ht (S + g) hW
  have h5 : t.mean (halfRange B K) (fun Z τ => bodyGain B K x₀ Z - C * √τ) (S + g) W
    ≤ homValue (bodyGain B K x₀) (halfRange B K) C (S + g) W := h4
  linarith

theorem touches_avg {r P : ℕ} (hr : 0 < r) (hP : 0 < P) (S : G) {W : ℝ} (hW : 0 ≤ W) :
    Touches B K x₀ (fun Z => avg (bodyGain B K x₀) (halfRange B K) C r P Z W) S := fun ζ hζ => by
  have h1 : ∀ i : ℕ, ∃ x ∈ K, ∀ g : G,
      homValue (bodyGain B K x₀) (halfRange B K) C S (W + i / (r : ℝ) ^ 2) - ζ - (B g x - B g x₀)
        ≤ homValue (bodyGain B K x₀) (halfRange B K) C (S + g) (W + i / (r : ℝ) ^ 2) := fun i =>
    touches_homValue hc hx₀ hb hC hT S (by positivity) ζ hζ
  choose x hx h2 using h1
  have hM := grid_pos hr hP
  set M := (r : ℝ) ^ 2 * P with hMdef
  have hconst : ∀ c : ℝ, 1 / M * ∑ _i ∈ range (r ^ 2 * P), c = c := fun c => by
    rw [sum_const, card_range, nsmul_eq_mul, hMdef]
    push_cast
    field_simp
  have hcard : ∑ _i ∈ range (r ^ 2 * P), 1 / M = 1 := by
    simpa only [mul_sum, mul_one] using hconst 1
  refine ⟨∑ i ∈ range (r ^ 2 * P), (1 / M) • x i,
    hc.sum_mem (fun _ _ => by positivity) hcard fun i _ => hx i, fun g => ?_⟩
  have h3 := sum_le_sum fun i (_ : i ∈ range (r ^ 2 * P)) => mul_le_mul_of_nonneg_left (h2 i g) (one_div_pos.2 hM).le
  simp only [← mul_sum, sum_sub_distrib] at h3
  rw [mul_sub, mul_sub, mul_sub, hconst, hconst] at h3
  have e : ∀ Z : G, avg (bodyGain B K x₀) (halfRange B K) C r P Z W
      = 1 / M * ∑ i ∈ range (r ^ 2 * P), homValue (bodyGain B K x₀) (halfRange B K) C Z (W + i / (r : ℝ) ^ 2) :=
    fun Z => by rw [avg, ← hMdef, one_div_mul_eq_div]
  simp only [map_sum, map_smul, smul_eq_mul, e, ← mul_sum]
  linarith

end

/-! ## The clock -/

theorem quarter {W : ℝ} (hW : 1 ≤ W) :
    1 ≤ W ^ (1 / 4 : ℝ) ∧ (W ^ (1 / 4 : ℝ)) ^ 4 = W ∧ (W ^ (1 / 4 : ℝ)) ^ 3 = W ^ (3 / 4 : ℝ) ∧
      √W = (W ^ (1 / 4 : ℝ)) ^ 2 := by
  have hW0 : 0 ≤ W := by linarith
  refine ⟨one_le_rpow hW (by norm_num), ?_, ?_, ?_⟩
  · rw [← rpow_natCast, ← rpow_mul hW0]; norm_num
  · rw [← rpow_natCast, ← rpow_mul hW0]; norm_num
  · rw [← rpow_natCast, ← rpow_mul hW0, sqrt_eq_rpow]; norm_num

theorem quarter_step {W s : ℝ} (hW : 1 ≤ W) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s / (⌈W ^ (3 / 4 : ℝ)⌉₊ : ℝ) ≤ 7 * ((W + s) ^ (1 / 4 : ℝ) - W ^ (1 / 4 : ℝ)) := by
  obtain ⟨ha1, ha4, ha3, -⟩ := quarter hW
  obtain ⟨-, hb4, -, -⟩ := quarter (by linarith : 1 ≤ W + s)
  have hab : W ^ (1 / 4 : ℝ) ≤ (W + s) ^ (1 / 4 : ℝ) := rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hP := Nat.le_ceil (W ^ (3 / 4 : ℝ))
  rw [← ha3] at hP ⊢
  set a := W ^ (1 / 4 : ℝ)
  set b := (W + s) ^ (1 / 4 : ℝ)
  have ha0 : 0 < a := by linarith
  have h1 : b ≤ 6 / 5 * a := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have : 1 ≤ a ^ 4 := one_le_pow₀ ha1
    rw [mul_pow, hb4]
    linarith
  refine (div_le_div_of_nonneg_left hs (by positivity) hP).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h2 : s = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by
    have : s = b ^ 4 - a ^ 4 := by rw [hb4, ha4]; ring
    rw [this]; ring
  have h3 : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 7 * a ^ 3 := by
    have hb0 : 0 ≤ b := by linarith
    have e1 : b ^ 3 ≤ (6 / 5 * a) ^ 3 := pow_le_pow_left₀ hb0 h1 3
    have e2 : b ^ 2 * a ≤ (6 / 5 * a) ^ 2 * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 h1 2) ha0.le
    have e3 : b * a ^ 2 ≤ 6 / 5 * a * a ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    have e4 : 0 < a ^ 3 := by positivity
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hab)
  linarith

theorem quarter_end {W : ℝ} (hW : 1 ≤ W) :
    √(W + (⌈W ^ (3 / 4 : ℝ)⌉₊ : ℝ)) ≤ √W + W ^ (1 / 4 : ℝ) / 2 + 1 / 2 := by
  obtain ⟨ha1, ha4, ha3, ha2⟩ := quarter hW
  have hP := (Nat.ceil_lt_add_one (by positivity : 0 ≤ W ^ (3 / 4 : ℝ))).le
  rw [ha2]
  rw [← ha3] at hP ⊢
  set a := W ^ (1 / 4 : ℝ)
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [← ha4]
  have : 0 ≤ a ^ 2 := by positivity
  have e : (a ^ 2 + a / 2 + 1 / 2) ^ 2 = a ^ 4 + a ^ 3 + 5 / 4 * a ^ 2 + a / 2 + 1 / 4 := by ring
  have : 1 ≤ a ^ 2 := one_le_pow₀ ha1
  linarith

/-! ## The learner -/

/-- **One learner for the best constant of the trees.** -/
theorem body_anytime (hc : Convex ℝ K) (hx₀ : x₀ ∈ K) (hb : BoundedOn B K) {C : ℝ} (hC : 0 ≤ C)
    (hT : TreeBound (bodyGain B K x₀) (halfRange B K) C) :
    ∃ x : Learner G E, x.InSet K ∧
      ∀ g : ℕ → G, (∀ t, halfRange B K (g t) ≤ 1) → ∀ T : ℕ,
        bodyRegret B K x g T ≤ C * √(1 + bodyEnergy B K g T)
          + (4 * C + 28) * (1 + bodyEnergy B K g T) ^ (1 / 4 : ℝ) := by
  have hG := gain_body hb hx₀
  set H := bodyGain B K x₀ with hH
  set N := halfRange B K with hN
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (4 * (3 * C + 20))
  have hr₀0 : 0 < r₀ := by
    have : (0 : ℝ) < r₀ := by linarith
    exact_mod_cast this
  let r : ℕ → ℕ := fun t => 2 ^ t * r₀
  let P : ℝ → ℕ := fun W => ⌈W ^ (3 / 4 : ℝ)⌉₊
  let ζ : ℕ → ℝ := fun t => (1 / 2) ^ t / 4 / (r t + 1)
  have hr : ∀ t, 0 < r t := fun t => by positivity
  have hP : ∀ W : ℝ, 1 ≤ W → 0 < P W := fun W hW => Nat.ceil_pos.2 (by positivity)
  have hζ : ∀ t, 0 < ζ t := fun t => by positivity
  -- the play in the state `(t, S, V)`
  have hplay : ∀ (t : ℕ) (S : G) (V : ℝ), ∃ x ∈ K, 0 ≤ V → ∀ g : G,
      avg H N C (r t) (P (1 + V)) S (1 + V) - ζ t - (B g x - B g x₀)
        ≤ avg H N C (r t) (P (1 + V)) (S + g) (1 + V) := fun t S V => by
    by_cases hV : 0 ≤ V
    · obtain ⟨x, hx, h1⟩ := touches_avg hc hx₀ hb hC hT (hr t) (hP (1 + V) (by linarith)) S
        (by linarith : 0 ≤ 1 + V) (ζ t) (hζ t)
      exact ⟨x, hx, fun _ => h1⟩
    · exact ⟨x₀, hx₀, fun h => absurd h hV⟩
  choose play hK hstep using hplay
  refine ⟨fun t past => play t (∑ i, past i) (∑ i, N (past i) ^ 2), fun t past => hK _ _ _, fun g hg T => ?_⟩
  -- the invariant
  have hinv : ∀ T : ℕ, ∑ t ∈ range T, (B (g t) (play t (∑ i ∈ range t, g i) (bodyEnergy B K g t)) - B (g t) x₀)
      + avg H N C (r T) (P (1 + bodyEnergy B K g T)) (∑ i ∈ range T, g i) (1 + bodyEnergy B K g T)
        ≤ (4 + C / 2) * (7 * ((1 + bodyEnergy B K g T) ^ (1 / 4 : ℝ) - 1)) + (1 - (1 / 2) ^ T) := by
    intro T
    induction T with
    | zero =>
      have h1 := avg_le hG hC hT (hr 0) (hP (1 + 0) (by norm_num)) 0 (by norm_num : (0 : ℝ) ≤ 1 + 0)
      rw [hG.zero] at h1
      simpa [bodyEnergy] using h1
    | succ T ih =>
      have hV : 0 ≤ bodyEnergy B K g T := sum_nonneg fun _ _ => sq_nonneg _
      have hn0 := hG.N_nonneg (g T)
      have hn1 : N (g T) ^ 2 ≤ 1 := pow_le_one₀ hn0 (hg T)
      have hW : 1 ≤ 1 + bodyEnergy B K g T := by linarith
      have eV : 1 + bodyEnergy B K g (T + 1) = 1 + bodyEnergy B K g T + N (g T) ^ 2 := by
        rw [bodyEnergy, sum_range_succ, ← bodyEnergy, add_assoc]
      rw [sum_range_succ, sum_range_succ _ T, eV]
      set S := ∑ i ∈ range T, g i
      set W := 1 + bodyEnergy B K g T with hWdef
      set x := play T S (bodyEnergy B K g T) with hx
      have h1 := avg_round hG hC hT (hr T) (hP W hW) hW (hζ T).le (ξ := B.flip x - B.flip x₀)
        (fun g' => hstep T S _ hV g') (hg T)
      have h2 := avg_mono hG hC hT (hr T) (hP W hW) (a := 2) (P' := P (W + N (g T) ^ 2)) two_pos
        (Nat.ceil_le_ceil (rpow_le_rpow (by linarith) (by linarith [sq_nonneg (N (g T))]) (by norm_num)))
        (S + g T) (by linarith [sq_nonneg (N (g T))] : 0 ≤ W + N (g T) ^ 2)
      have er : 2 * r T = r (T + 1) := by simp only [r, pow_succ]; ring
      rw [er] at h2
      have h3 := mul_le_mul_of_nonneg_left (quarter_step hW (sq_nonneg (N (g T))) hn1)
        (by linarith : 0 ≤ 4 + C / 2)
      have h4 : (3 * C + 20) / (r T : ℝ) ≤ (1 / 2) ^ T / 4 := by
        have h2T : (0 : ℝ) < 2 ^ T := by positivity
        have e : ((r T : ℕ) : ℝ) = 2 ^ T * r₀ := by simp only [r]; push_cast; ring
        rw [div_le_iff₀ (by exact_mod_cast hr T), e, one_div, inv_pow]
        field_simp
        linarith
      have h5 : ((r T : ℝ) + 1) * ζ T = (1 / 2) ^ T / 4 := by
        simp only [ζ]
        field_simp
      have h6 : (1 / 2 : ℝ) ^ (T + 1) = (1 / 2) ^ T / 2 := by rw [pow_succ]; ring
      simp only [LinearMap.sub_apply, LinearMap.flip_apply] at h1
      rw [h6]
      rw [h5] at h1
      simp only [P] at h1 h2 ih ⊢
      linarith
  have h1 := hinv T
  have hV : 0 ≤ bodyEnergy B K g T := sum_nonneg fun _ _ => sq_nonneg _
  have hW : 1 ≤ 1 + bodyEnergy B K g T := by linarith
  have h2 := le_avg hG hC hT (hr T) (hP _ hW) (∑ i ∈ range T, g i) (by linarith : 0 ≤ 1 + bodyEnergy B K g T)
  have h3 := mul_le_mul_of_nonneg_left (quarter_end hW) hC
  have h4 : 0 < (1 / 2 : ℝ) ^ T := by positivity
  have h5 : bodyRegret B K (fun t past => play t (∑ i, past i) (∑ i, N (past i) ^ 2)) g T
      = ∑ t ∈ range T, (B (g t) (play t (∑ i ∈ range t, g i) (bodyEnergy B K g t)) - B (g t) x₀)
        + H (∑ i ∈ range T, g i) := by
    have e : ∀ t, play t (∑ i : Fin t, g i) (∑ i : Fin t, N (g i) ^ 2)
        = play t (∑ i ∈ range t, g i) (bodyEnergy B K g t) := fun t => by
      rw [Fin.sum_univ_eq_sum_range (fun i => g i), Fin.sum_univ_eq_sum_range (fun i => N (g i) ^ 2), bodyEnergy]
    simp only [bodyRegret, hH, bodyGain, e, sum_sub_distrib, map_sum, LinearMap.sum_apply]
    ring
  rw [h5]
  simp only [P] at h1 h2
  have h6 := (quarter hW).1
  have h7 : 0 ≤ C * ((1 + bodyEnergy B K g T) ^ (1 / 4 : ℝ)) := by positivity
  linarith

end UnknownHorizon
