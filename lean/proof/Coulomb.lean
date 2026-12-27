import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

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
