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
  for target in [`Thomson.Email.Imported.lower,`Thomson.Email.Imported.penalty,
        `Thomson.Email.Imported.rates_maps,`Thomson.Email.Imported.profile,`Thomson.Email.Imported.rates,
        `Thomson.Email.Imported.rates_local,`Thomson.Email.Imported.rates_cuts] do
    if !(names.contains target) || (checked.find? target).isNone then
      throw <| IO.userError s!"Missing {target}"
  IO.println s!"Kernel replay completed. {count} declarations. {skipped} unsafe or partial entries excluded by Lean."

