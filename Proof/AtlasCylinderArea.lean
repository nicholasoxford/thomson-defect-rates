module

public import GeoLatitude
public import CompetitorRows
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

/-! # Exact area in longitude and height coordinates -/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Set MeasureTheory RoundCenter DyadicGeo
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

def chart (z : Center) (p : ℝ × ℝ) := latitude z p.2 p.1
def box : Set (ℝ × ℝ) := Ioc 0 (2*π) ×ˢ Ioc (-1:ℝ) 1

theorem chart_cont (z : Center) : Continuous (chart z) := by
  have h := (latitude_cont z).comp continuous_swap
  simp only [Function.comp_def,Prod.swap] at h
  unfold chart
  exact h

theorem latitude_law (z : Center) :
    (volume.restrict box).map (chart z) = ENNReal.ofReal (4*π) • round := by
  have eq : (volume.restrict box : Measure (ℝ × ℝ)) =
      (volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioc (-1:ℝ) 1)) := by
    rw [Measure.volume_eq_prod,Measure.prod_restrict,box]
  rw [eq]
  let : IsFiniteMeasure (ENNReal.ofReal (4*π) • round) := ⟨by simp; finiteness⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have cf := f.continuous.comp (chart_cont z)
  have hi : Integrable (fun x => f (chart z x))
      ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioc (-1:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (cf.continuousOn.integrableOn_compact
      (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_map (chart_cont z).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod_symm _ hi, integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,latitude_integral z f.continuous,intervalIntegral.integral_of_le
      (by norm_num : (-1:ℝ) ≤ 1)]
  simp only [latitudeMean,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π),
    integral_div,chart]
  field_simp
  ring

theorem scaled_law (n : ℕ) (z : Center) :
    ((ENNReal.ofReal (radius n ^ 2)) • volume.restrict box).map (chart z) =
      Competitor.area n := by
  rw [Measure.map_smul _ (chart_cont z).measurable.aemeasurable,latitude_law,smul_smul,← ENNReal.ofReal_mul (sq_nonneg _)]
  have id : radius n ^ 2 * (4*π) = n := by
    rw [radius,scale,div_pow,mul_pow,sq_sqrt pi_pos.le,sq_sqrt (Nat.cast_nonneg n)]
    field_simp
    ring
  rw [id, ENNReal.ofReal_natCast,Competitor.area]

end Thomson.Competitor.Cylinder

