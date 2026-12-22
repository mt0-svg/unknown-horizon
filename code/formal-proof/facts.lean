import Lean
import HorizonPrices.Solution
import UnknownHorizon.Solution

/-! For the badges of ci.yml: the hypotheses of six main theorems whose statement sets no condition (their explicit
binders whose type is a proposition), and the axioms used by all the theorems of the files config*.json, whose names are
read from these files. The conditions in the statements of the others are those of the paper. main_axioms.lean prints the
axioms of each theorem.
Run from the package root with `lake env lean code/formal-proof/facts.lean`. -/

open Lean Meta in
#eval show MetaM Unit from do
  let unconditional : List Name := [``UnknownHorizon.price_eq_martingaleConst, ``UnknownHorizon.N1, ``UnknownHorizon.U1,
    ``HorizonPrices.expertPrice_four_gt, ``HorizonPrices.expertPrice_four_lt_one, ``HorizonPrices.expertPrice_five_gt]
  let mut all : Array Name := #[]
  let mut configs := 0
  for f in ← System.FilePath.readDir "." do
    if f.fileName.startsWith "config" && f.fileName.endsWith ".json" then
      configs := configs + 1
      let json ← ofExcept (Json.parse (← IO.FS.readFile f.path))
      all := all ++ (← ofExcept (json.getObjValAs? (Array String) "theorem_names")).map String.toName
  let mut hyps := 0
  let mut axs : Array Name := #[]
  for n in unconditional do
    let c ← getConstInfo n
    hyps := hyps + (← forallTelescope c.type fun xs _ =>
      xs.foldlM (fun k x => do
        if (← x.fvarId!.getBinderInfo).isInstImplicit then return k
        return if ← isProp (← inferType x) then k + 1 else k) 0)
  for n in all do
    let .thmInfo _ ← getConstInfo n | throwError "{n} is not a theorem"
    for a in ← collectAxioms n do
      unless axs.contains a do axs := axs.push a
  IO.println s!"configurations {configs}"
  IO.println s!"theorems {all.size}"
  IO.println s!"hypotheses {hyps}"
  IO.println s!"axioms {axs.size}"
  IO.println s!"sorryAx {axs.contains ``sorryAx}"
