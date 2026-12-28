module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! The ordered Thomson energy. The diagonal contributes 0 by Lean's
convention for the inverse of zero. Feasibility excludes all other collisions. -/
noncomputable section
namespace Thomson

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Config (n : ℕ) := Fin n → Point

def Feasible {n : ℕ} (x : Config n) : Prop :=
  Function.Injective x ∧ ∀ i, ‖x i‖ = 1

def energy {n : ℕ} (x : Config n) : ℝ :=
  ∑ i, ∑ j, (dist (x i) (x j))⁻¹

def Minimizes {n : ℕ} (x : Config n) : Prop :=
  Feasible x ∧ ∀ y : Config n, Feasible y → energy x ≤ energy y

abbrev Ground (n : ℕ) := { x : Config n // Minimizes x }

end Thomson
