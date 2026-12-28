module

public import SphericalCrystallization.Defs
public import StrainConclusion

@[expose] public section

/-! Direct interface to Dave Goel's v3 definitions. This file imports
the definitions alone. His sphere theorem is not an axiom of this code. -/

noncomputable section
namespace Thomson.Trade
open Filter Topology
open scoped Real
abbrev SCPointSet := SphericalCrystallization.Config (SphericalCrystallization.unitSphere 2)
abbrev SCdist : ExtendedDistance :=
  SphericalCrystallization.geodesicDist (SphericalCrystallization.unitSphere 2)

def asGoel {n : ℕ} (x : Ground n) : SCPointSet n :=
  ⟨x.val, fun i => by
    simpa [SphericalCrystallization.unitSphere, Metric.mem_sphere] using x.property.1.2 i,
    x.property.1.1⟩

theorem energy_one {n : ℕ} (x : Config n) :
    SphericalCrystallization.rieszEnergy 1 x = energy x := by
  unfold SphericalCrystallization.rieszEnergy energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases eq : i = j
  · simp [eq]
  · simp [eq,dist_eq_norm,Real.rpow_neg_one]

theorem optimal_sequence (x : ∀ n, Ground n) :
    SphericalCrystallization.IsOptimalSequence (fun n => asGoel (x n)) := by
  refine Or.inl ⟨1,by norm_num,?_⟩
  intro n _ y
  rw [energy_one,energy_one]
  apply (x n).property.2 y.val
  exact ⟨y.property.2,fun i => by
    simpa [SphericalCrystallization.unitSphere, Metric.mem_sphere] using (y.property.1 i)⟩

/-- The first conjunct of Corollary 1.2, as a proposition. -/
def GoelSphere : Prop :=
  ∀ X : ∀ n, SCPointSet n, SphericalCrystallization.IsOptimalSequence X →
    SphericalCrystallization.IsAsymptoticallyHexagonalOn
      (SphericalCrystallization.unitSphere 2) publishedSpacing X

/-- Identify the exact simultaneous metric condition, not just the chord test. -/
theorem test_equiv (X : ∀ n, SCPointSet n) :
    SphericalCrystallization.IsAsymptoticallyHexagonalOn
      (SphericalCrystallization.unitSphere 2) publishedSpacing X ↔
    ∃ (ε : ℕ → ℝ) (E : ∀ n, Finset (Fin n)),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => ((E n).card : ℝ) / (n:ℝ)) atTop (𝓝 0) ∧
      ∀ n i, i ∉ E n → both SCdist (X n).val (ε n) i :=
  Iff.rfl

theorem from_sphere (goel : GoelSphere) (x : ∀ n, Ground n) :
    ∃ (ε : ℕ → ℝ) (E : ∀ n, Finset (Fin n)),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => ((E n).card : ℝ) / (n:ℝ)) atTop (𝓝 0) ∧
      ∀ n i, i ∉ E n → Cumulative.error (x n).val i ≤ |ε n| := by
  obtain ⟨ε,E,l,b,pass⟩ := (test_equiv _).mp (goel _ (optimal_sequence x))
  exact ⟨ε,E,l,b,fun n i hi => Cumulative.error_le_of_radial (abs_nonneg _)
    ((pass n i hi).radial (abs_nonneg _) (le_abs_self _))⟩

end Thomson.Trade

