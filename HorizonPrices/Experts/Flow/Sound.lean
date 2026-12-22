/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

public import HorizonPrices.Experts.Flow.Excess
public import HorizonPrices.Experts.Flow.Pack

@[expose] public section

/-!
# The check proves a bound

For the check `Cert.check`: if it accepts and `C` bounds the trees, then
`C ≥ 2 num / 10^6` (`bound_of_check`). At each clock the masses are a function `F` on the positions, and
`∑ F i U(i, w) + 2 G - 2 C D / 10^9` does not increase from one class to the next (`step_spec`) nor from one clock to the next
(`runs_spec`). At the last clock the start is found again at the doubled states, where `U` is doubled (`back_spec`).
-/

open Real UnknownHorizon

namespace HorizonPrices.Flow

/-! ## Ranges -/

theorem range_spec {tie a a' b b' : Bool} {m x : ℕ} (hm : 2 ≤ m)
    (h : cond (and a' (not a)) 1 (cond (and b' (not b)) 1 0) ≤ x ∧
      x < cond (and a' (not a)) 1 (cond (and b' (not b)) 1 0)
        + (cond tie 1 (m - 1) - cond (and a' (not a)) 1 (cond (and b' (not b)) 1 0))) :
    (tie = true → x = 0) ∧ (a = false → a' = true → 1 ≤ x) ∧ (b = false → b' = true → 1 ≤ x) ∧ x + 2 ≤ m := by
  cases tie <;> cases a <;> cases a' <;> cases b <;> cases b' <;> simp at h ⊢ <;> omega

theorem ranges_le (sw : List ℕ) (q : ℕ) {A B : List Bool} {M : List ℕ} (hA : A.length = M.length + 1)
    (hB : B.length = M.length + 1) (hM : ∀ m ∈ M, 2 ≤ m) :
    List.Forall₂ (fun (p : ℕ × ℕ) m => p.1 + p.2 ≤ m) (ranges sw q A B M) M := by
  induction M generalizing q A B with
  | nil =>
    match A, B, hA, hB with
    | [_], [_], _, _ => exact .nil
  | cons m M ih =>
    match A, B, hA, hB with
    | a :: a' :: A, b :: b' :: B, hA, hB =>
      have h2 := hM m (by simp)
      refine .cons ?_ (ih (q + 1) (Nat.succ.inj hA) (Nat.succ.inj hB) fun m' hm' => hM m' (by simp [hm']))
      cases sw.contains q <;> cases a <;> cases a' <;> cases b <;> cases b' <;> simp <;> omega

/-- The children of a state in the ranges: their gaps are below the bases, and their position is a shift. -/
theorem child_spec {A : List Bool} {M g : List ℕ} (hA : A.length = M.length + 1)
    (hg : List.Forall₂ (fun m x => x + 2 ≤ m) M g)
    (hd : ∀ r, A.getD r false = false → A.getD (r + 1) false = true → 1 ≤ g.getD r 0) :
    Bd M (child A g) ∧ pos M (child A g) + pos M (M.map fun _ => 1) = pos M g + move A M := by
  induction hg generalizing A with
  | nil =>
    match A, hA with
    | [_], _ => exact ⟨.nil, rfl⟩
  | @cons m x M g hx _ ih =>
    match A, hA with
    | a :: a' :: A, hA =>
      obtain ⟨h1, h2⟩ := ih (A := a' :: A) (Nat.succ.inj hA) fun r => hd (r + 1)
      have h3 : a = false → a' = true → 1 ≤ x := hd 0
      have h4 : m * pos M (child (a' :: A) g) + m * pos M (M.map fun _ => 1) = m * pos M g + m * move (a' :: A) M := by
        rw [← mul_add, h2, mul_add]
      refine ⟨.cons ?_ h1, ?_⟩
      · cases a <;> cases a' <;> simp <;> omega
      · simp only [child, pos, move, List.map_cons]
        generalize pos M (M.map fun _ => 1) = u at h4 ⊢
        cases a <;> cases a' <;> simp at h3 ⊢ <;> omega

/-- What the ranges say of a state. -/
theorem inR_spec {sw : List ℕ} {q : ℕ} {A B : List Bool} {M g : List ℕ} (hA : A.length = M.length + 1)
    (hB : B.length = M.length + 1) (hM : ∀ m ∈ M, 2 ≤ m) (h : InR (ranges sw q A B M) g) :
    (∀ r, q + r ∈ sw → g.getD r 0 = 0) ∧ (∀ r, A.getD r false = false → A.getD (r + 1) false = true → 1 ≤ g.getD r 0) ∧
      (∀ r, B.getD r false = false → B.getD (r + 1) false = true → 1 ≤ g.getD r 0) ∧
      List.Forall₂ (fun m x => x + 2 ≤ m) M g := by
  induction M generalizing q A B g with
  | nil =>
    match A, B, hA, hB with
    | [_], [_], _, _ =>
      cases h
      exact ⟨fun _ _ => rfl, fun r _ h => by simp at h, fun r _ h => by simp at h, .nil⟩
  | cons m M ih =>
    match A, B, hA, hB with
    | a :: a' :: A, b :: b' :: B, hA, hB =>
      cases h with
      | @cons _ x _ g hx hg =>
        obtain ⟨h1, h2, h3, h4⟩ := range_spec (hM m (by simp)) hx
        obtain ⟨i1, i2, i3, i4⟩ := ih (Nat.succ.inj hA) (Nat.succ.inj hB) (fun m' hm' => hM m' (by simp [hm'])) hg
        refine ⟨fun r hr => ?_, fun r => ?_, fun r => ?_, .cons h4 i4⟩
        · cases r with
          | zero => exact h1 (by simpa using hr)
          | succ r => exact i1 r (by rwa [add_assoc, add_comm 1 r])
        · cases r with
          | zero => exact h2
          | succ r => exact i2 r
        · cases r with
          | zero => exact h3
          | succ r => exact i3 r

theorem length_B {c : Cls} : c.B.length = c.A.length := by
  have h : ∀ (sw : List ℕ) (l : List Bool), (sw.foldl (fun l r => swapAt r l) l).length = l.length := fun sw => by
    induction sw with
    | nil => exact fun _ => rfl
    | cons r sw ih => exact fun l => (ih _).trans (length_swapAt r l)
  rw [Cls.B, h, List.length_map]

/-! ## Classes -/

/-- `U` at a position. -/
noncomputable def atPos (C : ℝ) (k : ℕ) (M : List ℕ) (w : ℝ) (i : ℕ) : ℝ := excess C k (unpos M i) w

/-- What the soundness uses of the information on a class: the digits of its mask, and the inequality of a move at the positions
where the mask is not `0`. -/
def Good (C : ℝ) (k β : ℕ) (M : List ℕ) (I : Info) : Prop :=
  (∀ i, I.mask / 2 ^ (β * i) % 2 ^ β < 2 ^ (β - 1)) ∧
    ∃ (sA sB : ℕ) (φA φB : ℕ → ℕ), I.da = β * sA ∧ I.db = β * sB ∧ ∀ i, I.mask / 2 ^ (β * i) % 2 ^ β ≠ 0 →
      φA i + pos M (M.map fun _ => 1) = i + sA ∧ φB i + pos M (M.map fun _ => 1) = i + sB ∧
        ∀ w : ℝ, 0 ≤ w → (atPos C k M (w + 1) (φA i) + atPos C k M (w + 1) (φB i)) / 2 + I.gain - C * (√(w + 1) - √w)
          ≤ atPos C k M w i

theorem good_zero (C : ℝ) (k β : ℕ) (M : List ℕ) : Good C k β M ⟨0, 0, 0, 0⟩ :=
  ⟨fun i => by simp, 0, 0, id, id, rfl, rfl, fun i hi => absurd (by simp) hi⟩

section

variable {k : ℕ} {C : ℝ} (hC : 0 ≤ C) (hT : TreeBound (expGain k) (expRange k) C) {β : ℕ} (hβ : 1 ≤ β) {M : List ℕ}
  (hk : M.length + 1 = k) (hM : ∀ m ∈ M, 2 ≤ m)
include hC hT hβ hk hM

omit hβ in
theorem good_info {c : Cls} (hA : c.A.length = M.length + 1) : Good C k β M (c.info β M) := by
  have : NeZero k := ⟨by omega⟩
  have hB : c.B.length = M.length + 1 := length_B.trans hA
  obtain ⟨F, h1, h2, h3⟩ := mask_val (β := β) (x := 2 ^ (β - 1) - 1) (ranges_le c.sw 0 hA hB hM) one_pos
    fun m hm => (by have := hM m hm; omega)
  rw [mul_one] at h1
  have hx : 2 ^ (β - 1) - 1 < 2 ^ (β - 1) := Nat.sub_lt (by positivity) one_pos
  have hx' : 2 ^ (β - 1) ≤ 2 ^ β := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have hdig : ∀ i, (c.info β M).mask / 2 ^ (β * i) % 2 ^ β = F i := fun i => by
    rw [Cls.info, h1]
    exact val_digit (fun i => ((h2 i).trans_lt hx).trans_le hx') i
  refine ⟨fun i => by rw [hdig]; exact (h2 i).trans_lt hx, move c.A M, move c.B M, fun i => pos M (child c.A (unpos M i)),
    fun i => pos M (child c.B (unpos M i)), rfl, rfl, fun i hi => ?_⟩
  rw [hdig] at hi
  obtain ⟨g, hg, rfl⟩ := h3 i hi
  obtain ⟨g1, g2, g3, g4⟩ := inR_spec hA hB hM hg
  have hbd : Bd M g := g4.imp fun _ _ h => by omega
  obtain ⟨a1, a2⟩ := child_spec hA g4 g2
  obtain ⟨b1, b2⟩ := child_spec hB g4 g3
  simp only [one_mul, atPos, unpos_pos hbd, unpos_pos a1, unpos_pos b1]
  refine ⟨a2, b2, fun w hw => ?_⟩
  exact excess_move hC hT (hA.trans hk) (by rw [← g4.length_eq]; exact hk) (fun r hr => g1 r (by rwa [zero_add])) g2 g3 hw

/-! ## One clock -/

omit hC hT hβ hk hM in
theorem pair_affine (a b : ℕ → ℝ) (t : ℝ) (h : ℕ →₀ ℕ) :
    pair (fun i => (a i + b i) / 2 + t) h = (pair a h + pair b h) / 2 + t * mass h := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add F F' h h' =>
    rw [pair_add, pair_add, pair_add, mass_add, h, h']
    push_cast
    ring
  | single i n =>
    simp only [pair_single, mass_single]
    ring

omit hC hT hk hM in
/-- One class at one clock. -/
theorem step_spec {I : List Info} (hI : ∀ x ∈ I, Good C k β M x) {m₀ : ℕ} (hm₀ : m₀ < 2 ^ (β - 1)) (pb lb : ℕ)
    {F N : ℕ →₀ ℕ} {st : St} (hr : st.rest = val β F) (hn : st.next = val β N * 2 ^ (β * pos M (M.map fun _ => 1)))
    (hm : mass F + mass N ≤ m₀) (e : Entry) {w : ℝ} (hw : 0 ≤ w) :
    ∃ F' N' : ℕ →₀ ℕ, (step β pb lb I st e).rest = val β F' ∧
      (step β pb lb I st e).next = val β N' * 2 ^ (β * pos M (M.map fun _ => 1)) ∧ mass F' + mass N' ≤ m₀ ∧
      pair (atPos C k M w) F' + pair (atPos C k M (w + 1)) N' + 2 * (step β pb lb I st e).g
          - 2 * C * (√(w + 1) - √w) * (step β pb lb I st e).js
        ≤ pair (atPos C k M w) F + pair (atPos C k M (w + 1)) N + 2 * st.g - 2 * C * (√(w + 1) - √w) * st.js := by
  have hgood : Good C k β M (I.getD e.c ⟨0, 0, 0, 0⟩) := by
    rw [List.getD_eq_getElem?_getD]
    cases h : I[e.c]? with
    | none => exact good_zero C k β M
    | some x => exact hI x (List.mem_of_getElem? h)
  have hpow : 2 ^ β = 2 * 2 ^ (β - 1) := by rw [← pow_succ', Nat.sub_add_cancel hβ]
  have hpos : 0 < 2 ^ (β - 1) := by positivity
  simp only [step]
  set c := I.getD e.c ⟨0, 0, 0, 0⟩ with hc
  obtain ⟨g1, sA, sB, φA, φB, eA, eB, g2⟩ := hgood
  obtain ⟨h, h1, h2, h3⟩ := extract hβ (F := F) (fun i => by have := le_mass F i; omega) (region β pb lb e.n e.D) g1
  rw [hr, h1]
  -- the masses
  have hF : F - (h + h) + (h + h) = F := by
    ext i
    have := h2 i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    omega
  have m1 : mass F = mass (F - (h + h)) + (mass h + mass h) := by rw [← mass_add, ← mass_add, hF]
  have v1 : val β F = val β (F - (h + h)) + (val β h + val β h) := by rw [← val_add, ← val_add, hF]
  have p1 : pair (atPos C k M w) F
      = pair (atPos C k M w) (F - (h + h)) + (pair (atPos C k M w) h + pair (atPos C k M w) h) := by
    rw [← pair_add, ← pair_add, hF]
  have hJ : val β h % (2 ^ β - 1) = mass h := val_mod (by omega)
  rw [hJ]
  refine ⟨F - (h + h), N + (h.mapDomain φA + h.mapDomain φB), ?_, ?_, ?_, ?_⟩
  · rw [Nat.shiftLeft_eq, pow_one]
    omega
  · rw [hn, val_add, val_add, add_mul, add_mul, val_mapDomain fun i hi => (g2 i (h3 i hi)).1,
      val_mapDomain fun i hi => (g2 i (h3 i hi)).2.1, Nat.shiftLeft_eq, Nat.shiftLeft_eq, eA, eB]
  · rw [mass_add, mass_add, mass_mapDomain, mass_mapDomain]
    omega
  · rw [pair_add, pair_add, pair_mapDomain, pair_mapDomain, p1]
    have h4 := pair_le (F := h) (u := fun i => (atPos C k M (w + 1) (φA i) + atPos C k M (w + 1) (φB i)) / 2
      + (c.gain - C * (√(w + 1) - √w))) (v := atPos C k M w) fun i hi => by
        have := (g2 i (h3 i hi)).2.2 w hw
        linarith
    rw [pair_affine] at h4
    push_cast
    linarith

omit hC hT hk hM in
/-- All the classes of one clock. -/
theorem foldl_spec {I : List Info} (hI : ∀ x ∈ I, Good C k β M x) {m₀ : ℕ} (hm₀ : m₀ < 2 ^ (β - 1)) (pb lb : ℕ)
    (es : List Entry) {F N : ℕ →₀ ℕ} {st : St} (hr : st.rest = val β F)
    (hn : st.next = val β N * 2 ^ (β * pos M (M.map fun _ => 1))) (hm : mass F + mass N ≤ m₀) {w : ℝ} (hw : 0 ≤ w) :
    ∃ F' N' : ℕ →₀ ℕ, (es.foldl (step β pb lb I) st).next = val β N' * 2 ^ (β * pos M (M.map fun _ => 1)) ∧
      mass F' + mass N' ≤ m₀ ∧
      pair (atPos C k M w) F' + pair (atPos C k M (w + 1)) N' + 2 * (es.foldl (step β pb lb I) st).g
          - 2 * C * (√(w + 1) - √w) * (es.foldl (step β pb lb I) st).js
        ≤ pair (atPos C k M w) F + pair (atPos C k M (w + 1)) N + 2 * st.g - 2 * C * (√(w + 1) - √w) * st.js := by
  induction es generalizing F N st with
  | nil => exact ⟨F, N, hn, hm, le_rfl⟩
  | cons e es ih =>
    obtain ⟨F₁, N₁, h1, h2, h3, h4⟩ := step_spec hβ hI hm₀ pb lb hr hn hm e hw
    obtain ⟨F₂, N₂, i1, i2, i3⟩ := ih h1 h2 h3
    exact ⟨F₂, N₂, i1, i2, i3.trans h4⟩

/-! ## The clocks -/

omit hC hT hβ hk hM in
/-- The square roots of the check. -/
theorem root_spec {lo hi w : ℕ} (h1 : lo * lo ≤ w * 10 ^ 18) (h2 : (w + 1) * 10 ^ 18 ≤ hi * hi) :
    √((w : ℝ) + 1) - √w ≤ ((hi - lo : ℕ) : ℝ) / 10 ^ 9 := by
  have h1' : (lo : ℝ) * lo ≤ w * 10 ^ 18 := by exact_mod_cast h1
  have h2' : ((w : ℝ) + 1) * 10 ^ 18 ≤ hi * hi := by exact_mod_cast h2
  have a1 : (lo : ℝ) / 10 ^ 9 ≤ √w := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  have a2 : √((w : ℝ) + 1) ≤ hi / 10 ^ 9 := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have a3 : √(w : ℝ) ≤ √((w : ℝ) + 1) := sqrt_le_sqrt (by linarith)
  have a4 : lo ≤ hi := by
    have h3 : (lo : ℝ) / 10 ^ 9 ≤ hi / 10 ^ 9 := a1.trans (a3.trans a2)
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).1 h3
  rw [Nat.cast_sub a4, sub_div]
  linarith

omit hM in
/-- From one clock to the last. -/
theorem runs_spec {c : Cert} (hcβ : c.β = β) (hcM : c.M = M) {I : List Info} (hI : ∀ x ∈ I, Good C k β M x) {m₀ : ℕ}
    (hm₀ : m₀ < 2 ^ (β - 1)) (sl : List Slice) {w G D : ℕ} {F : ℕ →₀ ℕ} (hm : mass F ≤ m₀)
    (h : runs c I sl w (val β F) G D = true) :
    ∃ (F' : ℕ →₀ ℕ) (G' D' : ℕ), back β M c.start (val β F') = true ∧ mass F' ≤ m₀ ∧ 1 ≤ G' ∧
      c.num * (2 * D') ≤ G' * 10 ^ 15 ∧
      pair (atPos C k M ((w + sl.length : ℕ) : ℝ)) F' + 2 * G' - 2 * C * D' / 10 ^ 9
        ≤ pair (atPos C k M w) F + 2 * G - 2 * C * D / 10 ^ 9 := by
  have : NeZero k := ⟨by omega⟩
  induction sl generalizing w G D F with
  | nil =>
    simp only [runs, Bool.and_eq_true, Nat.ble_eq, hcβ, hcM] at h
    exact ⟨F, G, D, h.1, hm, h.2.1, h.2.2, le_rfl⟩
  | cons s sl ih =>
    simp only [runs, Bool.and_eq_true, Nat.ble_eq, hcβ, hcM] at h
    obtain ⟨-, ⟨h1, h2⟩, h3⟩ := h
    have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    obtain ⟨F₁, N, e1, e2, e3⟩ := foldl_spec hβ hI hm₀ c.pb c.lb s.es (F := F) (N := 0)
      (st := ⟨val β F, 0, 0, 0⟩) rfl (by simp) (by simpa using hm) hw
    set st := s.es.foldl (step β c.pb c.lb I) ⟨val β F, 0, 0, 0⟩ with hst
    rw [e1, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity)] at h3
    obtain ⟨F', G', D', i1, i2, i3, i4, i5⟩ := ih (by omega) h3
    refine ⟨F', G', D', i1, i2, i3, i4, ?_⟩
    have h4 : w + (s :: sl).length = w + 1 + sl.length := by rw [List.length_cons]; omega
    rw [h4]
    refine i5.trans ?_
    have h5 : 0 ≤ pair (atPos C k M w) F₁ := pair_nonneg (fun i => excess_nonneg hC hT _ hw) F₁
    have h6 := mul_le_mul_of_nonneg_left (root_spec h1 h2) (by positivity : 0 ≤ 2 * C * st.js)
    simp only [pair_zero, Nat.cast_zero, mul_zero] at e3
    have h7 : 2 * C * ((D + st.js * (s.hi - s.lo) : ℕ) : ℝ) / 10 ^ 9
        = 2 * C * D / 10 ^ 9 + 2 * C * st.js * (((s.hi - s.lo : ℕ) : ℝ) / 10 ^ 9) := by
      push_cast
      ring
    rw [h7]
    push_cast at e3 ⊢
    linarith

omit hC hT hβ hk hM in
/-- The masses taken back at the doubled states. -/
theorem back_spec {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (l : List (List ℕ × ℕ)) {F : ℕ →₀ ℕ} (hF : mass F < 2 ^ β)
    (h : back β M l (val β F) = true) :
    (l.map fun p => (p.2 : ℝ) * u (pos M (p.1.map (2 * ·)))).sum ≤ pair u F := by
  induction l generalizing F with
  | nil => exact pair_nonneg hu F
  | cons p l ih =>
    obtain ⟨g, n⟩ := p
    simp only [back, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    set i := pos M (g.map (2 * ·)) with hi
    rw [Nat.shiftRight_eq_div_pow, val_digit fun i => (le_mass F i).trans_lt hF] at h1
    have hs : F - Finsupp.single i n + Finsupp.single i n = F := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h3
      · subst h3
        omega
      · omega
    have v1 : val β F = val β (F - Finsupp.single i n) + n * 2 ^ (β * i) := by rw [← val_single, ← val_add, hs]
    have m1 : mass F = mass (F - Finsupp.single i n) + n := by
      conv_lhs => rw [← hs]
      rw [mass_add, mass_single]
    have p1 : pair u F = pair u (F - Finsupp.single i n) + n * u i := by rw [← pair_single, ← pair_add, hs]
    have h3 := ih (F := F - Finsupp.single i n) (by omega) (by
      rw [← h2]
      congr 1
      rw [Nat.shiftLeft_eq]
      omega)
    rw [List.map_cons, List.sum_cons, p1]
    linarith

omit hC hT hβ hk hM in
theorem start_spec (l : List (List ℕ × ℕ)) : ∃ F : ℕ →₀ ℕ, startSum β M l = val β F ∧ mass F = startMass l ∧
    ∀ u : ℕ → ℝ, pair u F = (l.map fun p => 2 * (p.2 : ℝ) * u (pos M p.1)).sum := by
  induction l with
  | nil => exact ⟨0, by simp [startSum], by simp [startMass], fun u => by simp⟩
  | cons p l ih =>
    obtain ⟨g, n⟩ := p
    obtain ⟨F, h1, h2, h3⟩ := ih
    refine ⟨F + Finsupp.single (pos M g) (2 * n), ?_, ?_, fun u => ?_⟩
    · rw [startSum, val_add, val_single, h1, Nat.shiftLeft_eq]
    · rw [startMass, mass_add, mass_single, h2]
    · rw [pair_add, pair_single, h3, List.map_cons, List.sum_cons]
      push_cast
      ring

omit hC hT hβ hk hM in
theorem small_spec {M g : List ℕ} (h : small M g = true) : Bd M g ∧ Bd M (g.map (2 * ·)) := by
  induction M generalizing g with
  | nil =>
    match g, h with
    | [], _ => exact ⟨.nil, .nil⟩
  | cons m M ih =>
    match g, h with
    | x :: g, h =>
      simp only [small, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨h1, h2⟩ := ih h.2
      exact ⟨.cons (by omega) h1, .cons (by beta_reduce; omega) h2⟩

end

/-! ## The bound -/

/-- **Soundness of the check**, for every number `k` of experts: a constant that bounds the trees is at least twice the bound of an
accepted certificate. -/
theorem bound_of_check {c : Cert} (h : c.check = true) {k : ℕ} (hk : c.M.length + 1 = k) {C : ℝ} (hC : 0 ≤ C)
    (hT : TreeBound (expGain k) (expRange k) C) : 2 * ((c.num : ℝ) / 10 ^ 6) ≤ C := by
  have : NeZero k := ⟨by omega⟩
  simp only [Cert.check, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hβ, hW⟩, hlen⟩, hM, hcls, hst, hmass, hrun⟩ := h
  have hgood : ∀ x ∈ c.cls.map (Cls.info c.β c.M), Good C k c.β c.M x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact good_info hC hT hk hM (hcls y hy)
  obtain ⟨F, s1, s2, s3⟩ := start_spec (β := c.β) (M := c.M) c.start
  rw [s1] at hrun
  obtain ⟨F', G, D, r1, r2, r3, r4, r5⟩ := runs_spec hC hT hβ hk rfl rfl hgood (m₀ := startMass c.start)
    (by omega) c.sl s2.le hrun
  have hpow : 2 ^ (c.β - 1) ≤ 2 ^ c.β := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have hclock : ((c.W + c.sl.length : ℕ) : ℝ) = 4 * (c.W : ℝ) := by
    rw [hlen]
    push_cast
    ring
  rw [hclock] at r5
  have hW0 : (0 : ℝ) ≤ c.W := Nat.cast_nonneg _
  have b1 := back_spec (u := atPos C k c.M (4 * (c.W : ℝ))) (fun i => excess_nonneg hC hT _ (by positivity)) c.start
    (by omega) r1
  -- the doubled states at the last clock are worth the start
  have b2 : (c.start.map fun p => (p.2 : ℝ) * atPos C k c.M (4 * (c.W : ℝ)) (pos c.M (p.1.map (2 * ·)))).sum
      = pair (atPos C k c.M c.W) F := by
    rw [s3]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    obtain ⟨d1, d2⟩ := small_spec (hst p hp)
    rw [atPos, atPos, unpos_pos d1, unpos_pos d2, excess_double hC hT _ hW0]
    ring
  rw [b2] at b1
  simp only [Nat.cast_zero, mul_zero, zero_div] at r5
  have k1 : (G : ℝ) ≤ C * D / 10 ^ 9 := by linarith
  have k2 : (1 : ℝ) ≤ G := by exact_mod_cast r3
  have k3 : (c.num : ℝ) * (2 * D) ≤ G * 10 ^ 15 := by exact_mod_cast r4
  have k4 : (0 : ℝ) < D := by
    rcases (Nat.cast_nonneg D : (0 : ℝ) ≤ D).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, zero_div] at k1
      linarith
    · exact h0
  have k5 : (c.num : ℝ) * (2 * D) ≤ C * 10 ^ 6 * D := by
    refine k3.trans ((mul_le_mul_of_nonneg_right k1 (by positivity)).trans (le_of_eq ?_))
    ring
  have k6 : (c.num : ℝ) * 2 ≤ C * 10 ^ 6 := le_of_mul_le_mul_right (by linarith) k4
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

end HorizonPrices.Flow
