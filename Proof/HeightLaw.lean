module

public import CapProfile
public import RoundCenter

@[expose] public section

noncomputable section
namespace Thomson.Spherical
open MeasureTheory Real Set Legendre RoundCenter
local instance sphMeas : MeasurableSpace Center := borel Center
local instance sphBor : BorelSpace Center := ⟨rfl⟩

def height (z x : Center) : ℝ := inner ℝ z.val x.val
abbrev slice (z : Center) (c : ℝ) := closedCap z.val c

theorem compact_sphere : CompactSpace Center := by
  have compact : IsCompact {p : Point | ‖p‖ = 1} := by
    simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0:Point) 1
  exact isCompact_iff_compactSpace.mp compact

theorem integrable {μ : Measure Center} [IsFiniteMeasure μ]
    {f : Center → ℝ} (h : Continuous f) : Integrable f μ := by
  let : CompactSpace Center := compact_sphere
  exact integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ)

theorem height_cont (z : Center) : Continuous (height z) :=
  continuous_const.inner continuous_subtype_val

theorem height_bounds (z x : Center) : height z x ∈ Icc (-1:ℝ) 1 := by
  have h := abs_real_inner_le_norm z.val x.val
  rw [z.property, x.property, one_mul] at h
  exact abs_le.mp h

theorem height_self (z : Center) : height z z = 1 := by
  rw [height, real_inner_self_eq_norm_sq, z.property, one_pow]

theorem slice_meas (z : Center) (c : ℝ) : MeasurableSet (slice z c) :=
  closedCap_measurable z.val c

theorem map_slice (z : Center) {c : ℝ} (hc : -1 ≤ c) :
    (round.restrict (slice z c)).map (height z) =
      ENNReal.ofReal (1/2) • (volume.restrict (Icc c 1)) := by
  apply Measure.ext_of_Icc
  intro a b _
  rw [Measure.map_apply (height_cont z).measurable measurableSet_Icc,
      Measure.restrict_apply ((height_cont z).measurable measurableSet_Icc),
      Measure.smul_apply, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, Real.volume_Icc]
  have hs : height z ⁻¹' Icc a b ∩ slice z c = zone z.val (max a c) (min b 1) := by
    ext x
    change (a ≤ height z x ∧ height z x ≤ b) ∧ c ≤ height z x ↔
      max a c ≤ height z x ∧ height z x ≤ min b 1
    rw [max_le_iff, le_min_iff]
    have := (height_bounds z x).2
    tauto
  rw [hs, smul_eq_mul]
  by_cases h : max a c ≤ min b 1
  · have e := law z.val z.property _ _ (hc.trans (le_max_right _ _)) h (min_le_right _ _)
    rw [← ENNReal.ofReal_mul (by norm_num), mul_comm, ← div_eq_mul_one_div, ← e,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have he : zone z.val (max a c) (min b 1) = ∅ := by
      ext x
      simp [zone, Icc_eq_empty_of_lt (lt_of_not_ge h)]
    rw [he, measure_empty, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), mul_zero]

theorem integral_L (z : Center) (j : ℕ) (α : ℝ) :
    (∫ x in slice z (cos α), L j (height z x) ∂round) = cap j α := by
  rw [← integral_map (height_cont z).measurable.aemeasurable
        (continuous_L j).aestronglyMeasurable,
      map_slice z (neg_one_le_cos α), integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_Icc_eq_integral_Ioc,
      cap_height, intervalIntegral.integral_of_le (cos_le_one α), integral_div]
  ring
end Thomson.Spherical
