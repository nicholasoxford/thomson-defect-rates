/-
Check the direct application of three compiled results in a fresh
Lean kernel environment. No part of the proof imports this program.
-/
import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[
    {module := `AtomicImportedProof},
    {module := `GeoAssemble},
    {module := `AtlasGlobeFinish}] {} (level := .private)
  let k := env.toKernelEnv
  let name := `Thomson.Check.application
  if (k.find? name).isSome then throw <| IO.userError "Unexpected duplicate"
  let goal := mkApp2 (mkConst `And)
    (mkConst `Thomson.Email.SimultaneousRates)
    (mkConst `Thomson.Email.Schedule)
  let proof := mkApp2 (mkConst `Thomson.Email.Imported.rates)
    (mkConst `Thomson.Competitor.Cylinder.Globe.atlas)
    (mkConst `Thomson.DyadicGeo.ShellMix.collar_input)
  let evidence : ConstantInfo := .thmInfo {
    name := name
    levelParams := []
    type := goal
    value := proof }
  let result ← k.replay ((∅ : Std.HashMap Name ConstantInfo).insert name evidence)
  let some (.thmInfo e) := result.find? name | throw <| IO.userError "Missing theorem"
  if e.type != goal || e.value != proof then throw <| IO.userError "Unexpected declaration"
  IO.println "Lean kernel accepted the application of Imported.rates to Globe.atlas and ShellMix.collar_input."
  IO.println "Conclusion: Thomson.Email.SimultaneousRates ∧ Thomson.Email.Schedule"
