import Lean
import UnknownHorizon.Solution

/-! For the badges of ci.yml: the hypotheses of three main theorems whose statement sets no condition (their explicit
binders whose type is a proposition), and the axioms used by them and by the two main theorems on convex bodies. The
conditions of the latter two (`K` convex, not empty, losses bounded on `K` and not all constant) are those of the paper.
The axioms of every theorem of the files config*.json are printed by main_axioms.lean.
Run with `lake env lean code/formal-proof/facts.lean`. -/

open Lean Meta in
#eval show MetaM Unit from do
  let mut hyps := 0
  let mut axs : Array Name := #[]
  for n in [``UnknownHorizon.price_eq_martingaleConst, ``UnknownHorizon.N1, ``UnknownHorizon.U1] do
    let c ← getConstInfo n
    hyps := hyps + (← forallTelescope c.type fun xs _ =>
      xs.foldlM (fun k x => do
        if (← x.fvarId!.getBinderInfo).isInstImplicit then return k
        return if ← isProp (← inferType x) then k + 1 else k) 0)
  for n in [``UnknownHorizon.price_eq_martingaleConst, ``UnknownHorizon.N1, ``UnknownHorizon.U1,
      ``UnknownHorizon.bodyPrice_eq_martingaleConst, ``UnknownHorizon.K1] do
    for a in ← collectAxioms n do
      unless axs.contains a do axs := axs.push a
  IO.println s!"hypotheses {hyps}"
  IO.println s!"axioms {axs.size}"
  IO.println s!"sorryAx {axs.contains ``sorryAx}"
