import Lean.CoreM
import Lean.Util.FoldConsts

/- Inspect references in kernel declarations directly. This traversal deliberately
   does not consult Lean's cache of precomputed axiom reports. A visited set
   handles, for example, the links from inductive types to their constructors
   and back. The kernel, not this reachability check, validates recursion. -/
open Lean

def main (args : List String) : IO Unit := do
  let mod :: first :: rest := args | throw <| IO.userError "expected module and root names"
  initSearchPath (← findSysroot)
  let env := (← importModules #[{module := mod.toName}] {} (level := .private)).toKernelEnv
  let mut pending := ((first :: rest).map String.toName).toArray
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throw <| IO.userError s!"Missing {name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial: {name}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throw <| IO.userError s!"Unexpected axiom: {name}"
      found := found.insert name
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then pending := pending.push dep
  IO.println s!"Visited {seen.size} declarations. Axioms: {found.toList}"
  for name in [`Thomson.Email.Imported.profile, `Thomson.Competitor.Cylinder.Globe.atlas,
      `Thomson.DyadicGeo.ShellMix.collar_input, `Thomson.Trade.from_sphere,
      `Thomson.Trade.cost_from_goel] do
    IO.println s!"{name} reached={seen.contains name}"
