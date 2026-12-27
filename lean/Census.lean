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
  IO.println s!"Checking names and kinds in {args.length} modules"
  (← IO.getStdout).flush
  let mut seen : Std.HashMap Name ConstantInfo := {}
  for arg in args do
    let mut count := 0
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
        IO.println s!"{mod} {name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
        continue
      count := count + 1
      if let some other := seen[name]? then
        if ci != other then
          match ci, other with
          | .thmInfo a, .thmInfo b =>
            unless a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
                a.all == b.all do throw <| IO.userError s!"Theorem mismatch {name}"
          | _, _ => throw <| IO.userError s!"Collision {name}"
        IO.println s!"Duplicate {mod} {name}"
      seen := seen.insert name ci
    IO.println s!"Count {mod} {count}"
  IO.println s!"Unique checked declaration names: {seen.size}"
