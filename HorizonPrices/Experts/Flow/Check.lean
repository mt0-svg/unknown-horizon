/-
Copyright (c) 2026 mt0-svg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: mt0-svg
-/
module

@[expose] public section

/-!
# The check of a flow certificate, for the kernel

A certificate gives a lower bound `num / 10^6` for the price of `k` experts
(`HorizonPrices.Experts.Flow.Sound`). Its check `Cert.check` is a Boolean function on natural numbers, evaluated by the kernel
with its arithmetic on large numbers. This file uses the core library only.

A *state* is the list of the gaps `g_r = s_r - s_(r+1)` between `k` integers in decreasing order. Its position is
`∑ g_r M_1 ... M_(r-1)`, with one base for each gap, and a function `a` on the states is the number `∑ a(g) 2^(β pos(g))`.

A *class* of moves is a set `A` of places and a list of exchanges of neighbours that are tied. A move of the class adds `1` at the
places of `A`, or at the places of its complement, which the exchanges bring to a set `B`. At one clock `rest` is the mass not yet
moved. A class moves `X = (rest >>> 1) &&& region &&& mask`. The mask has the digits `2^(β-1) - 1` at the states where the class
is allowed. So `2 X` is at most `rest` in every digit, for any number `region`: nothing is assumed about the regions.
-/

namespace HorizonPrices.Flow

/-! ## States and classes -/

/-- The position of a state in the bases `M`. -/
def pos : List Nat → List Nat → Nat
  | m :: M, g :: gs => g + m * pos M gs
  | _, _ => 0

/-- The gaps after `1` is added at the places of `A`. -/
def child : List Bool → List Nat → List Nat
  | a :: b :: A, g :: gs => (g + a.toNat - b.toNat) :: child (b :: A) gs
  | _, _ => []

/-- The entries `r` and `r + 1` exchanged. -/
def swapAt : Nat → List Bool → List Bool
  | 0, a :: b :: l => b :: a :: l
  | r + 1, a :: l => a :: swapAt r l
  | _, l => l

/-- A class of moves: the places of `A`, and the exchanges that bring its complement to `B`. -/
structure Cls where
  A : List Bool
  sw : List Nat

/-- The complement of `A` after the exchanges. -/
def Cls.B (c : Cls) : List Bool := c.sw.foldl (fun l r => swapAt r l) (c.A.map not)

/-- The values allowed for the gaps from the place `r` on, as pairs (least value, number of values): `0` for a gap that an
exchange crosses, and at least `1` where a set has the place after the gap and not the place before. At most `m - 2`. -/
def ranges (sw : List Nat) : Nat → List Bool → List Bool → List Nat → List (Nat × Nat)
  | r, a :: a' :: A, b :: b' :: B, m :: M =>
    (cond (and a' (not a)) 1 (cond (and b' (not b)) 1 0),
      cond (sw.contains r) 1 (m - 1) - cond (and a' (not a)) 1 (cond (and b' (not b)) 1 0))
      :: ranges sw (r + 1) (a' :: A) (b' :: B) M
  | _, _, _, _ => []

/-- `∑ x 2^(d g)` over `lo ≤ g < lo + n`. -/
def maskSum (d x lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => maskSum d x lo n + x <<< (d * (lo + n))

/-- `x` in the digits of the states whose gaps are in the ranges, `d` bits for each unit of the first gap. -/
def mask (x : Nat) : List (Nat × Nat) → List Nat → Nat → Nat
  | (lo, n) :: R, m :: M, d => maskSum d (mask x R M (d * m)) lo n
  | _, _, _ => x

/-- The shift of the positions, plus `1` for each gap, when `1` is added at the places of `A`. -/
def move : List Bool → List Nat → Nat
  | a :: b :: A, m :: M => (1 + a.toNat - b.toNat) + m * move (b :: A) M
  | _, _ => 0

/-- What the check uses of a class. -/
structure Info where
  mask : Nat
  da : Nat
  db : Nat
  gain : Nat

/-- The mask, the two shifts in bits, and `1` when both sets have the first place. -/
def Cls.info (β : Nat) (M : List Nat) (c : Cls) : Info :=
  ⟨mask (2 ^ (β - 1) - 1) (ranges c.sw 0 c.A c.B M) M β, β * move c.A M, β * move c.B M,
    ((c.A.headD false).toNat * (c.B.headD false).toNat)⟩

/-! ## One clock -/

/-- One class at one clock: its index, the number of intervals of its region, the intervals. -/
structure Entry where
  c : Nat
  n : Nat
  D : Nat

/-- One clock `w`: integers `lo ≤ 10^9 √w` and `hi ≥ 10^9 √(w + 1)`, and the classes used. -/
structure Slice where
  lo : Nat
  hi : Nat
  es : List Entry

/-- `n` intervals of positions, `pb` bits for the first position and `lb` for the length, as a number with all the bits of their
digits. -/
def region (β pb lb : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, D => region β pb lb n (D >>> (pb + lb))
      + (2 ^ (β * (D >>> pb % 2 ^ lb)) - 1) <<< (β * (D % 2 ^ pb))

/-- The mass not yet moved, the mass of the next clock (positions plus `1` for each gap), the number of moves, those that separate
the leaders. -/
structure St where
  rest : Nat
  next : Nat
  js : Nat
  g : Nat

/-- One class at one clock. -/
def step (β pb lb : Nat) (I : List Info) (st : St) (e : Entry) : St :=
  let c := I.getD e.c ⟨0, 0, 0, 0⟩
  let X := (st.rest >>> 1 &&& region β pb lb e.n e.D) &&& c.mask
  ⟨st.rest - X <<< 1, st.next + (X <<< c.da + X <<< c.db), st.js + X % (2 ^ β - 1), st.g + c.gain * (X % (2 ^ β - 1))⟩

/-! ## The certificate -/

/-- A certificate: the bound times `10^6`, the bits of a digit, the bases, the bits of an interval, the classes, the first clock, the
start as pairs (state, half of its mass), the clocks from `W` to `4 W - 1`. -/
structure Cert where
  num : Nat
  β : Nat
  M : List Nat
  pb : Nat
  lb : Nat
  cls : List Cls
  W : Nat
  start : List (List Nat × Nat)
  sl : List Slice

/-- `∑ 2 h 2^(β pos(g))` over the start. -/
def startSum (β : Nat) (M : List Nat) : List (List Nat × Nat) → Nat
  | [] => 0
  | (g, h) :: l => startSum β M l + (2 * h) <<< (β * pos M g)

/-- The total mass of the start. -/
def startMass : List (List Nat × Nat) → Nat
  | [] => 0
  | (_, h) :: l => startMass l + 2 * h

/-- `2 g_r < m_r` for every gap, and as many gaps as bases. -/
def small : List Nat → List Nat → Bool
  | [], [] => true
  | m :: M, g :: gs => and (Nat.ble (2 * g + 1) m) (small M gs)
  | _, _ => false

/-- The masses `h` of the start are taken from `a` at the doubled states, one after the other. -/
def back (β : Nat) (M : List Nat) : List (List Nat × Nat) → Nat → Bool
  | [], _ => true
  | (g, h) :: l, a =>
    and (Nat.ble h (a >>> (β * pos M (g.map (2 * ·))) % 2 ^ β)) (back β M l (a - h <<< (β * pos M (g.map (2 * ·)))))

/-- The clocks from `w` on, from the masses `a`. `G` counts the moves that separate the leaders, `D` is the sum of the numbers of
moves times `hi - lo`. -/
def runs (c : Cert) (I : List Info) : List Slice → Nat → Nat → Nat → Nat → Bool
  | [], _, a, G, D => and (back c.β c.M c.start a) (and (Nat.ble 1 G) (Nat.ble (c.num * (2 * D)) (G * 10 ^ 15)))
  | s :: l, w, a, G, D =>
    let st := s.es.foldl (step c.β c.pb c.lb I) ⟨a, 0, 0, 0⟩
    -- the first test makes the kernel evaluate the masses at each clock, in place of one deep evaluation at the end
    and (Nat.ble a a) (and (and (Nat.ble (s.lo * s.lo) (w * 10 ^ 18)) (Nat.ble ((w + 1) * 10 ^ 18) (s.hi * s.hi)))
      (runs c I l (w + 1) (st.next >>> (c.β * pos c.M (c.M.map fun _ => 1))) (G + st.g) (D + st.js * (s.hi - s.lo))))

/-- The check. -/
def Cert.check (c : Cert) : Bool :=
  and (and (and (Nat.ble 1 c.β) (Nat.ble 1 c.W)) (Nat.beq c.sl.length (3 * c.W)))
    (and (c.M.all (Nat.ble 2))
      (and (c.cls.all fun x => Nat.beq x.A.length (c.M.length + 1))
        (and (c.start.all fun x => small c.M x.1)
          (and (Nat.ble (startMass c.start + 1) (2 ^ (c.β - 1)))
            (runs c (c.cls.map (Cls.info c.β c.M)) c.sl c.W (startSum c.β c.M c.start) 0 0)))))

end HorizonPrices.Flow
