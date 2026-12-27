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
  let env ← importModules #[
    {module := `Init},
    {module := `Mathlib.Algebra.BigOperators.Fin},
    {module := `Mathlib.Algebra.BigOperators.Group.Finset.Basic},
    {module := `Mathlib.Algebra.BigOperators.Ring.Finset},
    {module := `Mathlib.Algebra.Group.Defs},
    {module := `Mathlib.Algebra.Order.Archimedean.Basic},
    {module := `Mathlib.Algebra.Order.BigOperators.Ring.Finset},
    {module := `Mathlib.Algebra.Order.Floor.Ring},
    {module := `Mathlib.Algebra.Order.ToIntervalMod},
    {module := `Mathlib.Algebra.QuadraticDiscriminant},
    {module := `Mathlib.Algebra.Ring.GeomSum},
    {module := `Mathlib.Analysis.Calculus.ContDiff.Basic},
    {module := `Mathlib.Analysis.Calculus.ContDiff.Bounds},
    {module := `Mathlib.Analysis.Calculus.ContDiff.Convolution},
    {module := `Mathlib.Analysis.Calculus.ContDiff.Deriv},
    {module := `Mathlib.Analysis.Calculus.ContDiff.Operations},
    {module := `Mathlib.Analysis.Calculus.ContDiff.RCLike},
    {module := `Mathlib.Analysis.Calculus.Deriv.Add},
    {module := `Mathlib.Analysis.Calculus.Deriv.Basic},
    {module := `Mathlib.Analysis.Calculus.Deriv.Comp},
    {module := `Mathlib.Analysis.Calculus.Deriv.Inv},
    {module := `Mathlib.Analysis.Calculus.Deriv.Inverse},
    {module := `Mathlib.Analysis.Calculus.Deriv.MeanValue},
    {module := `Mathlib.Analysis.Calculus.Deriv.Mul},
    {module := `Mathlib.Analysis.Calculus.Deriv.Pow},
    {module := `Mathlib.Analysis.Calculus.Deriv.Prod},
    {module := `Mathlib.Analysis.Calculus.Deriv.Star},
    {module := `Mathlib.Analysis.Calculus.FDeriv.Equiv},
    {module := `Mathlib.Analysis.Calculus.FDeriv.OfCompLeft},
    {module := `Mathlib.Analysis.Calculus.FDeriv.Symmetric},
    {module := `Mathlib.Analysis.Calculus.MeanValue},
    {module := `Mathlib.Analysis.Calculus.ParametricIntegral},
    {module := `Mathlib.Analysis.Calculus.ParametricIntervalIntegral},
    {module := `Mathlib.Analysis.Calculus.Rademacher},
    {module := `Mathlib.Analysis.Calculus.TangentCone.Defs},
    {module := `Mathlib.Analysis.Calculus.TangentCone.Real},
    {module := `Mathlib.Analysis.Complex.Basic},
    {module := `Mathlib.Analysis.Complex.Liouville},
    {module := `Mathlib.Analysis.Complex.RealDeriv},
    {module := `Mathlib.Analysis.Convex.Basic},
    {module := `Mathlib.Analysis.Convex.Combination},
    {module := `Mathlib.Analysis.Convex.PathConnected},
    {module := `Mathlib.Analysis.Fourier.FourierTransform},
    {module := `Mathlib.Analysis.InnerProductSpace.Basic},
    {module := `Mathlib.Analysis.InnerProductSpace.Calculus},
    {module := `Mathlib.Analysis.InnerProductSpace.Dual},
    {module := `Mathlib.Analysis.InnerProductSpace.PiL2},
    {module := `Mathlib.Analysis.InnerProductSpace.Projection.Reflection},
    {module := `Mathlib.Analysis.Normed.Affine.AddTorsor},
    {module := `Mathlib.Analysis.Normed.Module.Connected},
    {module := `Mathlib.Analysis.Normed.Module.FiniteDimension},
    {module := `Mathlib.Analysis.Normed.Operator.Prod},
    {module := `Mathlib.Analysis.Normed.Ring.InfiniteSum},
    {module := `Mathlib.Analysis.PSeries},
    {module := `Mathlib.Analysis.Real.Pi.Bounds},
    {module := `Mathlib.Analysis.Real.Sqrt},
    {module := `Mathlib.Analysis.SpecialFunctions.Complex.Arg},
    {module := `Mathlib.Analysis.SpecialFunctions.Complex.Log},
    {module := `Mathlib.Analysis.SpecialFunctions.ExpDeriv},
    {module := `Mathlib.Analysis.SpecialFunctions.Gamma.Basic},
    {module := `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform},
    {module := `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral},
    {module := `Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation},
    {module := `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals},
    {module := `Mathlib.Analysis.SpecialFunctions.Integrals.Basic},
    {module := `Mathlib.Analysis.SpecialFunctions.PolarCoord},
    {module := `Mathlib.Analysis.SpecialFunctions.Pow.Real},
    {module := `Mathlib.Analysis.SpecialFunctions.SmoothTransition},
    {module := `Mathlib.Analysis.SpecialFunctions.Sqrt},
    {module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv},
    {module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic},
    {module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds},
    {module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv},
    {module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse},
    {module := `Mathlib.Analysis.SpecificLimits.Basic},
    {module := `Mathlib.Analysis.SpecificLimits.Normed},
    {module := `Mathlib.Basic.Real.Basic},
    {module := `Mathlib.Data.Fintype.Basic},
    {module := `Mathlib.Data.Fintype.Prod},
    {module := `Mathlib.Data.Int.Interval},
    {module := `Mathlib.Data.Nat.Choose.Sum},
    {module := `Mathlib.Data.Real.Basic},
    {module := `Mathlib.Geometry.Euclidean.Triangle},
    {module := `Mathlib.Geometry.Euclidean.Volume.Measure},
    {module := `Mathlib.LinearAlgebra.Basis.Fin},
    {module := `Mathlib.LinearAlgebra.Determinant},
    {module := `Mathlib.LinearAlgebra.Matrix.Block},
    {module := `Mathlib.LinearAlgebra.Matrix.NonsingularInverse},
    {module := `Mathlib.MeasureTheory.Constructions.HaarToSphere},
    {module := `Mathlib.MeasureTheory.Function.Jacobian},
    {module := `Mathlib.MeasureTheory.Function.JacobianOneDim},
    {module := `Mathlib.MeasureTheory.Group.Integral},
    {module := `Mathlib.MeasureTheory.Integral.Average},
    {module := `Mathlib.MeasureTheory.Integral.Bochner.Basic},
    {module := `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap},
    {module := `Mathlib.MeasureTheory.Integral.Bochner.Set},
    {module := `Mathlib.MeasureTheory.Integral.DominatedConvergence},
    {module := `Mathlib.MeasureTheory.Integral.IntegralEqImproper},
    {module := `Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun},
    {module := `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus},
    {module := `Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts},
    {module := `Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic},
    {module := `Mathlib.MeasureTheory.Integral.Prod},
    {module := `Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace},
    {module := `Mathlib.MeasureTheory.Measure.Haar.NormedSpace},
    {module := `Mathlib.MeasureTheory.Measure.HasOuterApproxClosed},
    {module := `Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls},
    {module := `Mathlib.MeasureTheory.Measure.Prod},
    {module := `Mathlib.MeasureTheory.Measure.Regular},
    {module := `Mathlib.NumberTheory.Harmonic.EulerMascheroni},
    {module := `Mathlib.Tactic.Abel},
    {module := `Mathlib.Tactic.FieldSimp},
    {module := `Mathlib.Tactic.FunProp},
    {module := `Mathlib.Tactic.GCongr},
    {module := `Mathlib.Tactic.IntervalCases},
    {module := `Mathlib.Tactic.Linarith},
    {module := `Mathlib.Tactic.NormNum},
    {module := `Mathlib.Tactic.Positivity},
    {module := `Mathlib.Tactic.Ring},
    {module := `Mathlib.Topology.Algebra.MetricSpace.Lipschitz},
    {module := `Mathlib.Topology.Compactness.Compact},
    {module := `Mathlib.Topology.Connected.Clopen},
    {module := `Mathlib.Topology.ContinuousMap.Weierstrass},
    {module := `Mathlib.Topology.EMetricSpace.BoundedVariation},
    {module := `Mathlib.Topology.LocallyFinite},
    {module := `Mathlib.Topology.MetricSpace.Thickening},
    {module := `Mathlib.Topology.Order.IntermediateValue}] {} (level := .private)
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
        IO.println s!"Skipping compiler auxiliary {name}"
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
    `Thomson.DyadicGeo.ShellMix.mix_jets,
    `Thomson.DyadicGeo.ShellMix.mixed_rep,
    `Thomson.DyadicGeo.ShellMix.test_bounds,
    `Thomson.DyadicGeo.ShellMix.screen_metric_error,
    `Thomson.DyadicGeo.ShellMix.mix_tests,
    `Thomson.DyadicGeo.ShellMix.mixed_disk,
    `Thomson.DyadicGeo.ShellMix.controls_mix,
    `Thomson.DyadicGeo.ShellMix.uniform_mixed_family,
    `Thomson.DyadicGeo.ShellMix.atlasMaps_cover,
    `Thomson.DyadicGeo.LocalMetric.gram,
    `Thomson.DyadicGeo.LocalMetric.hessian_bound,
    `Thomson.DyadicGeo.LocalMetric.polar_control,
    `Thomson.DyadicGeo.MapFamily.positiveMaps,
    `Thomson.DyadicGeo.ShellMix.ScaleData.positive_cover,
    `Thomson.DyadicGeo.MapFamily.tensor_near,
    `Thomson.DyadicGeo.MapFamily.tensor_positive,
    `Thomson.DyadicGeo.Frame.raw_tensor,
    `Thomson.DyadicGeo.Frame.models,
    `Thomson.DyadicGeo.Frame.scaled,
    `Thomson.DyadicGeo.ShellField.Controlled.bounds,
    `Thomson.DyadicGeo.ShellMix.ScaleData.controlled,
    `Thomson.DyadicGeo.ShellMix.ScaleData.models,
    `Thomson.DyadicGeo.ShellMix.map_input,
    `Thomson.DyadicGeo.ShellMix.collar_input,
    `Thomson.DyadicGeo.ShellMix.geometry,
    `Thomson.Email.fast_tolerance,
    `Thomson.Competitor.Cylinder.Globe.cut_charts,
    `Thomson.Competitor.Cylinder.Globe.atlas,
    `Thomson.Competitor.Cylinder.Globe.upper] do
    if !(names.contains target) || (checked.find? target).isNone then
      throw <| IO.userError s!"Missing {target}"
  IO.println s!"Kernel replay completed. {count} declarations. {skipped} unsafe or partial entries excluded by Lean."

