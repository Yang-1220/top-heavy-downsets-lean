import Lean
import Lean.Replay

/-!
Read the project's object files as data. Import only the external dependencies
into a fresh environment, then submit every project declaration to Lean's
kernel again, including private and generated declarations. Refuse categories
that would otherwise be skipped. The script itself is not part of the proof.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  unless mods.contains `U265 do throw (IO.userError "missing root")
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for mod in mods do
    unless mod.getRoot == `U265 do throw (IO.userError s!"unexpected project module {mod}")
    let (data, _) ← readModuleData (← findOLean mod)
    for imp in data.imports do
      if imp.module.getRoot == `U265 then
        unless mods.contains imp.module do throw (IO.userError s!"missing {imp.module}")
      else if !imports.any (·.module == imp.module) then
        imports := imports.push imp
    IO.println s!"input {mod}  declarations={data.constants.size}"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throw (IO.userError s!"disallowed project declaration {ci.name}")
      if decls.contains ci.name then throw (IO.userError s!"duplicate {ci.name}")
      if let .thmInfo _ := ci then count := count + 1
      decls := decls.insert ci.name ci
  let base ← importModules imports {} (trustLevel := 0)
  if base.header.moduleNames.any (·.getRoot == `U265) then
    throw (IO.userError "project code in the external base")
  for n in decls.keys do
    if base.contains n then throw (IO.userError s!"name collision {n}")
  IO.println s!"external modules={base.header.modules.size}  project modules in base=0"
  let env ← base.replay decls
  let names := decls.keys.toArray.qsort Name.quickLt
  for n in names do
    unless env.contains n do throw (IO.userError s!"failed to replay {n}")
    let (_, st) := ((CollectAxioms.collect n).run env).run {}
    for ax in st.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throw (IO.userError s!"unexpected axiom {ax} in {n}")
    IO.println s!"checked {n} {st.axioms}"
  for n in [`U265.hall_transfer, `U265.expansion, `U265.neighborhood_bound,
      `U265.conjecture12_nat, `U265.conjecture12, `U265.dhl_conjecture12,
      `U265.sharp_real, `U265.optimal, `U265.neighborhood_sharp] do
    unless (decls[n]? matches some (.thmInfo _)) do throw (IO.userError s!"absent theorem {n}")
  IO.println s!"PASS  modules={mods.length}  declarations={decls.size}  theorem entries={count}"
