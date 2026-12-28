module

public import CompetitorPartition

@[expose] public section

/-!
# Neutral-cell cancellation and exact cardinality

Each entry is the bilinear interaction of two signed point-minus-area
charges on the *unit* sphere. When both atoms coincide the point-point
term is 0. With injective sites this is just the requested self omission.
-/

noncomputable section
namespace Thomson.Competitor
open MeasureTheory Real Set RoundCenter
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

variable {n k m : ℕ} {μ : Fin k → Measure Center} {ν : Measure Center}

def debit (x : Fin k → Center) (μ : Fin k → Measure Center) (i j : Fin k) :=
  K (x i) (x j) - pot (μ j) (x i) - pot (μ i) (x j) + pairing (μ i) (μ j)

theorem debit_sum (x : Fin k → Center) (μ : Fin k → Measure Center) :
    (∑ i, ∑ j, debit x μ i j) =
      raw x - 2 * (∑ i, ∑ j, pot (μ j) (x i)) + ∑ i, ∑ j, pairing (μ i) (μ j) := by
  simp only [debit, raw, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [show (∑ i, ∑ j, pot (μ i) (x j)) = ∑ i, ∑ j, pot (μ j) (x i) from Finset.sum_comm]
  ring

theorem unitCells.identity (h : unitCells n μ) (x : Fin k → Center)
    (size : k + m = n)
    (partition : (∑ i, μ i) + (m : ℝ≥0∞) • ν = area n)
    [IsProbabilityMeasure ν] {a : ℕ} (dom : ν ≤ area a) :
    expected x ν m = (n:ℝ)^2 + (∑ i, ∑ j, debit x μ i j) - m * pairing ν ν := by
  let := h.1
  have atoms : (∑ i, ∑ j, pot (μ j) (x i)) + m * cross x ν = (k:ℝ) * n := by
    rw [cross, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [h.split partition, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have cells : (∑ i, ∑ j, pairing (μ i) (μ j)) + m * (∑ i, pairing (μ i) ν) =
      (k:ℝ) * n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [h.integrate partition dom, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have rest : (∑ i, pairing (μ i) ν) + m * pairing ν ν = (n:ℝ) := by
    rw [show (∑ i, pairing (μ i) ν) = ∑ i, pairing ν (μ i) from
      Finset.sum_congr rfl (fun _ _ => pairing_swap dom)]
    exact h.integrate partition dom _
  have pop : (k:ℝ) + m = n := by exact_mod_cast size
  rw [debit_sum, expected]
  linarith only [atoms, cells, congrArg (fun a : ℝ => (m:ℝ)*a) rest,
    congrArg (fun a : ℝ => (n:ℝ)*a) pop]

/-- The complete signed energy cannot exceed the contribution of the
already chosen cells. The argument covers the zero-leftover case. -/
theorem unitCells.competitor (h : unitCells n μ) (x : Fin k → Center)
    (inj : Function.Injective x) :
    ∃ y : Config n, Feasible y ∧ energy y ≤ (n:ℝ)^2 + (∑ i, ∑ j, debit x μ i j) ∧
      (∀ i, (x i).val ∈ range y) := by
  have size : k + (n-k) = n := Nat.add_sub_of_le h.count
  obtain ⟨ν,a,prob,dom,eq⟩ := h.complete size
  obtain ⟨y, hy, cost, retained⟩ := fill_config dom x inj size
  rw [h.identity x size eq dom] at cost
  exact ⟨y, hy, cost.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
    (pairing_nonneg _ _))), retained⟩

end Thomson.Competitor
