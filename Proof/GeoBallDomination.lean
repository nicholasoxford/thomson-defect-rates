module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Comparing measures by small balls of uniform reference mass

No covering multiplicity estimate is needed. For a compact K inside an
open U, count pairs in K × U whose distance is at most r, for r smaller
than the separation to the complement. Integrating first in the second
variable gives the exact count, while the opposite order gives the
desired upper bound.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Metric Set
open scoped ENNReal

theorem domination_of_ball_mass {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [SFinite μ] [SFinite ν] [Measure.InnerRegular μ]
    [Measure.OuterRegular ν]
    (mass : ∀ δ : ℝ, 0 < δ → ∃ (r : ℝ) (m : ℝ≥0∞), r ≤ δ ∧ m ≠ 0 ∧ m ≠ ∞ ∧
      (∀ x, ν (closedBall x r) = m) ∧ (∀ x, μ (closedBall x r) ≤ m)) :
    μ ≤ ν := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [hA.measure_eq_iSup_isCompact μ,A.measure_eq_iInf_isOpen ν]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun k =>
    le_iInf fun U => le_iInf fun hU => le_iInf fun u => ?_
  obtain ⟨δ,hδ,sep⟩ := k.exists_cthickening_subset_open u (hK.trans hU)
  obtain ⟨r,m,hr,pos,fin,uniform,bd⟩ := mass δ hδ
  let S := {z : X × X | dist z.1 z.2 ≤ r}
  have ms : MeasurableSet S :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have left : ((μ.restrict K).prod (ν.restrict U)) S = m * μ K := by
    rw [Measure.prod_apply ms,← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem k.measurableSet] with x hx
    have inc := (closedBall_subset_closedBall hr (x := x)).trans
      ((closedBall_subset_cthickening hx δ).trans sep)
    have e : Prod.mk x ⁻¹' S = closedBall x r := by
      ext y
      change dist x y ≤ r ↔ dist y x ≤ r
      rw [dist_comm]
    rw [e,Measure.restrict_apply measurableSet_closedBall,inter_eq_self_of_subset_left inc,uniform]
  apply (ENNReal.mul_le_mul_iff_right pos fin).mp
  rw [← left,Measure.prod_apply_symm ms,← setLIntegral_const]
  refine lintegral_mono fun y => ?_
  change μ.restrict K (closedBall y r) ≤ m
  exact (Measure.restrict_le_self (μ := μ) (s := K) _).trans (bd y)

end Thomson.DyadicGeo
