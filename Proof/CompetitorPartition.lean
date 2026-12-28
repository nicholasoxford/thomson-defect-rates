module

public import CompetitorFill

@[expose] public section

/-!
# Extracting a probability law from uncovered area

Even a partial family of unit masses dominated in aggregate by population
area suffices. No regularity of boundaries or of the uncovered region enters
the sampling step.
-/

noncomputable section
namespace Thomson.Competitor
open MeasureTheory Real Set RoundCenter
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

variable {n k m : ℕ} {μ : Fin k → Measure Center} {ν : Measure Center}

def unitCells (n : ℕ) (μ : Fin k → Measure Center) : Prop :=
  (∀ i, IsProbabilityMeasure (μ i)) ∧ (∑ i, μ i) ≤ area n

theorem unitCells.of_sets (s : Fin k → Set Center)
    (meas : ∀ i, MeasurableSet (s i))
    (disj : Pairwise (Function.onFun Disjoint s))
    (mass : ∀ i, area n (s i) = 1) :
    unitCells n (fun i => (area n).restrict (s i)) := by
  constructor
  · exact fun i => ⟨(Measure.restrict_apply_univ _).trans (mass i)⟩
  · rw [← Measure.sum_fintype, ← Measure.restrict_iUnion disj meas]
    exact Measure.restrict_le_self

theorem unitCells.dom (h : unitCells n μ) (i : Fin k) : μ i ≤ area n := by
  apply le_trans _ h.2
  exact Finset.single_le_sum (f := μ) (fun _ _ => bot_le) (Finset.mem_univ i)

theorem unitCells.mass (h : unitCells n μ) :
    (∑ i, μ i) univ = k := by
  let := h.1
  simp [Measure.finsetSum_apply]

theorem unitCells.count (h : unitCells n μ) : k ≤ n := by
  have bound := h.2 univ
  rw [h.mass] at bound
  simpa [area] using bound

theorem unitCells.complete (h : unitCells n μ) (size : k + m = n) :
    ∃ (ν : Measure Center) (a : ℕ), IsProbabilityMeasure ν ∧ ν ≤ area a ∧
      (∑ i, μ i) + (m : ℝ≥0∞) • ν = area n := by
  let := h.1
  let B := area n - ∑ i, μ i
  have rest : B univ = m := by
    rw [show B = _ from rfl, Measure.sub_apply MeasurableSet.univ h.2, h.mass]
    simp [area, ← size, add_comm (k:ℝ≥0∞)]
  have partition : (∑ i, μ i) + B = area n := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le h.2
  by_cases zero : m = 0
  · subst m
    rw [Nat.cast_zero] at rest
    rw [Measure.measure_univ_eq_zero.mp rest] at partition
    exact ⟨round,1,round_probability,by simp [area],by simpa using partition⟩
  have p : (m:ℝ≥0∞) ≠ 0 := by exact_mod_cast zero
  have t : (m:ℝ≥0∞) ≠ ∞ := by finiteness
  refine ⟨(m:ℝ≥0∞)⁻¹ • B, n, ⟨?_⟩, ?_, ?_⟩
  · rw [Measure.smul_apply, rest, smul_eq_mul, ENNReal.inv_mul_cancel p t]
  · have le : B ≤ area n := by rw [← partition]; exact Measure.le_add_left le_rfl
    apply le_trans _ le
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (ENNReal.inv_le_one.mpr (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero))
  · rw [smul_smul, ENNReal.mul_inv_cancel p t, one_smul, partition]

/-- Potential of the full family, including the normalized leftover. -/
theorem unitCells.split (h : unitCells n μ)
    (partition : (∑ i, μ i) + (m : ℝ≥0∞) • ν = area n) (z : Center) :
    (∑ i, pot (μ i) z) + m * pot ν z = (n:ℝ) := by
  have dom : (m:ℝ≥0∞) • ν ≤ area n := by rw [← partition]; exact Measure.le_add_left le_rfl
  have tot := area_pot n z
  unfold pot at tot ⊢
  rw [← partition, integral_add_measure ((area_int z n).mono_measure h.2)
    ((area_int z n).mono_measure dom), integral_finsetSum_measure
    (fun i _ => (area_int z n).mono_measure (h.dom i)),
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast] at tot
  exact tot

theorem unitCells.integrate (h : unitCells n μ)
    (partition : (∑ i, μ i) + (m : ℝ≥0∞) • ν = area n)
    [IsProbabilityMeasure ν] {a : ℕ} (dom : ν ≤ area a)
    (σ : Measure Center) [IsProbabilityMeasure σ] :
    (∑ i, pairing σ (μ i)) + m * pairing σ ν = (n:ℝ) := by
  let := h.1
  have ok (i : Fin k) (_ : i ∈ Finset.univ) : Integrable (pot (μ i)) σ := pot_int (h.dom i)
  have eq := congrArg (fun f : Center → ℝ => ∫ z, f z ∂σ)
    (funext (h.split partition))
  change (∫ z, (∑ i, pot (μ i) z) + m * pot ν z ∂σ) = ∫ _ : Center, (n:ℝ) ∂σ at eq
  rw [integral_add (integrable_finsetSum _ ok) ((pot_int dom).const_mul _),
    integral_finsetSum _ ok, integral_const_mul, integral_const] at eq
  simpa [pairing] using eq

end Thomson.Competitor
