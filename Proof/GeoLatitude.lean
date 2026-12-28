module

public import GeoLatitudeOrbit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Integral by averaging longitude at each height

The circle through a point is the orbit of a one-parameter group
preserving the round probability measure. Averaging in the group
leaves the spherical integral unchanged. The resulting function
of height has the uniform distribution on the interval from −1 to 1.
-/

noncomputable section
namespace Thomson.DyadicGeo
open Real Set Spherical RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def latitudeMean (z : Center) (f : Center → ℝ) (h : ℝ) :=
  (∫ s in (0:ℝ)..2*π, f (latitude z h s)) / (2*π)

theorem latitudeMean_cont (z : Center) {f : Center → ℝ} (cf : Continuous f) :
    Continuous (latitudeMean z f) := by
  have c : Continuous (Function.uncurry (fun h s => f (latitude z h s))) :=
    cf.comp (latitude_cont z)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) c 0 (2*π)).div_const _

theorem latitudeMean_shift (z : Center) (f : Center → ℝ) (p : Center) :
    (∫ s in (0:ℝ)..2*π, f (act (latitudeSpin z s) p)) / (2*π) =
      latitudeMean z f (height z p) := by
  obtain ⟨a,ha⟩ := latitude_exists z p
  let g := fun s => f (latitude z (height z p) s)
  have eq (s : ℝ) : f (act (latitudeSpin z s) p) = g (s+a) := by
    unfold g
    rw [← latitudeSpin_shift,ha]
  have per : Function.Periodic g (2*π) := fun s =>
    congrArg f (latitude_periodic z (height z p) s)
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
    per.intervalIntegral_add_eq a 0,zero_add]
  rfl

theorem latitudeMean_integral (z : Center) {f : Center → ℝ} (cf : Continuous f) :
    (∫ p, f p ∂round) = ∫ p, latitudeMean z f (height z p) ∂round := by
  let F (s : ℝ) (p : Center) := f (act (latitudeSpin z s) p)
  let : CompactSpace Center := compact_sphere
  have hc : Continuous (Function.uncurry F) := cf.comp (latitudeSpin_cont z)
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 (2*π))).prod round) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    have k : IsCompact (Icc 0 (2*π) ×ˢ (univ : Set Center)) := isCompact_Icc.prod isCompact_univ
    exact (hc.continuousOn.integrableOn_compact (μ := volume.prod round) k).mono_set
      (fun _ hx => ⟨Ioc_subset_Icc_self hx.1,hx.2⟩)
  have inv (s : ℝ) : (∫ p, F s p ∂round) = ∫ p, f p ∂round := by
    have e := latitudeSpin_preserving z s
    unfold F
    rw [← integral_map e.measurable.aemeasurable cf.aestronglyMeasurable,e.map_eq]
  have np : 2*π ≠ 0 := by positivity
  have nn : 0 ≤ 2*π := by positivity
  calc
    _ = (∫ s in (0:ℝ)..2*π, ∫ p, F s p ∂round) / (2*π) := by
      simp_rw [inv]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ np]
    _ = _ := by
      rw [intervalIntegral.integral_of_le nn, integral_integral_swap hi, ← integral_div]
      apply integral_congr_ae
      filter_upwards with p
      rw [← intervalIntegral.integral_of_le nn]
      exact latitudeMean_shift z f p

theorem latitude_integral (z : Center) {f : Center → ℝ} (cf : Continuous f) :
    (∫ p, f p ∂round) = (1/2) * ∫ h in (-1:ℝ)..1, latitudeMean z f h := by
  have full : slice z (-1) = univ := eq_univ_of_forall fun p => (height_bounds z p).1
  have law := map_slice z (le_refl (-1:ℝ))
  rw [full,Measure.restrict_univ] at law
  rw [latitudeMean_integral z cf,← integral_map (height_cont z).measurable.aemeasurable
      (latitudeMean_cont z cf).aestronglyMeasurable,
    law, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]

end Thomson.DyadicGeo
