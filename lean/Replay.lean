/-
Adapted from Lean 4.35.0 LeanChecker.lean
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license. Authors Kim Morrison, Sebastian Ullrich.
The runner replays one module at a time over Mathlib in dependency order.
It is never imported into the proofs.
-/
import Lean.CoreM
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "Expected module names")
  IO.println s!"Reading Mathlib before replay of {args.length} modules"
  (← IO.getStdout).flush
  let env ← importModules #[{module := `Mathlib}] {} (level := .private)
  let mut checked := env.toKernelEnv
  let mut names : NameSet := ∅
  let mut count := 0
  let mut number := 0
  let mut skipped := 0
  for arg in args do
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    let mod := arg.toName
    let file ← findOLean mod
    let mut files := #[file]
    let server := OLeanLevel.server.adjustFileName file
    let priv := OLeanLevel.private.adjustFileName file
    if ← server.pathExists then files := files.push server
    if ← priv.pathExists then files := files.push priv
    let parts ← readModuleDataParts files
    let some (last,_) := parts.back? | throw <| IO.userError s!"Empty module {mod}"
    for name in last.constNames, ci in last.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Extra axiom {name}"
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Compiler auxiliary omitted {name}"
        skipped := skipped+1
        continue
      if let some ci' := checked.find? name then
        unless names.contains name do
          throw <| IO.userError s!"Unexpected collision with a library declaration {name}"
        if ci' != ci then
          match ci', ci with
          | .thmInfo a, .thmInfo b =>
            unless a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
                a.all == b.all do throw <| IO.userError s!"Theorem mismatch {name}"
          | _, _ => throw <| IO.userError s!"Declaration collision {name}"
        continue
      names := names.insert name
      fresh := fresh.insert name ci
    number := number + 1
    IO.println s!"Checking {number}/{args.length} {mod} ({fresh.size})"
    (← IO.getStdout).flush
    checked ← checked.replay fresh
    count := count + fresh.size
  for target in [
    `OAI.AtomicTriangular.Construction.interpolation_margins,
    `Thomson.Competitor.Cylinder.Globe.atlas,
    `Thomson.Competitor.Cylinder.Globe.cut_charts,
    `Thomson.Competitor.Cylinder.Globe.upper,
    `Thomson.DyadicGeo.DiskMoment.Green.chart_metric,
    `Thomson.DyadicGeo.DiskMoment.Green.half_pair,
    `Thomson.DyadicGeo.Frame.models,
    `Thomson.DyadicGeo.Frame.raw_tensor,
    `Thomson.DyadicGeo.Frame.scaled,
    `Thomson.DyadicGeo.Gnomonic.sky_comparison,
    `Thomson.DyadicGeo.LocalMetric.gram,
    `Thomson.DyadicGeo.LocalMetric.hessian_bound,
    `Thomson.DyadicGeo.LocalMetric.polar_control,
    `Thomson.DyadicGeo.MapFamily.positiveMaps,
    `Thomson.DyadicGeo.MapFamily.tensor_near,
    `Thomson.DyadicGeo.MapFamily.tensor_positive,
    `Thomson.DyadicGeo.ShellField.Controlled.bounds,
    `Thomson.DyadicGeo.ShellMix.ScaleData.controlled,
    `Thomson.DyadicGeo.ShellMix.ScaleData.models,
    `Thomson.DyadicGeo.ShellMix.ScaleData.positive_cover,
    `Thomson.DyadicGeo.ShellMix.atlasMaps_cover,
    `Thomson.DyadicGeo.ShellMix.collar_input,
    `Thomson.DyadicGeo.ShellMix.controls_mix,
    `Thomson.DyadicGeo.ShellMix.geometry,
    `Thomson.DyadicGeo.ShellMix.map_input,
    `Thomson.DyadicGeo.ShellMix.mix_jets,
    `Thomson.DyadicGeo.ShellMix.mix_tests,
    `Thomson.DyadicGeo.ShellMix.mixed_disk,
    `Thomson.DyadicGeo.ShellMix.mixed_rep,
    `Thomson.DyadicGeo.ShellMix.screen_metric_error,
    `Thomson.DyadicGeo.ShellMix.test_bounds,
    `Thomson.DyadicGeo.ShellMix.uniform_mixed_family,
    `Thomson.Email.Imported.actual,
    `Thomson.Email.Imported.envelope,
    `Thomson.Email.Imported.large_origin,
    `Thomson.Email.Imported.lower,
    `Thomson.Email.Imported.penalty,
    `Thomson.Email.Imported.profile,
    `Thomson.Email.Imported.rates,
    `Thomson.Email.Imported.rates_cuts,
    `Thomson.Email.Imported.rates_local,
    `Thomson.Email.Imported.rates_maps,
    `Thomson.Email.Verified.all_rates,
    `Thomson.Email.Verified.fixed_tolerance,
    `Thomson.Email.Verified.minimum_energy,
    `Thomson.Email.Verified.schedule,
    `Thomson.Email.Verified.simultaneous_test,
    `Thomson.Email.Verified.vanishing_tolerance] do
    if !(names.contains target) || (checked.find? target).isNone then
      throw <| IO.userError s!"Missing {target}"
  IO.println s!"Kernel replay completed. {count} declarations. {skipped} unsafe or partial entries excluded by Lean."

