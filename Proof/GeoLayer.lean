module

public import HeightLaw
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Continuous cap mass and its height pairing

Under the round probability measure each height level is null. The
integral over a closed cap consequently varies continuously even at
the poles. Fubini identifies its pairing with a scalar function with
the spherical pairing against a primitive of that function.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real MeasureTheory Spherical RoundCenter Set Filter Topology
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def sliceMass (z : Center) (F : Center → ℝ) (h : ℝ) :=
  ∫ p in slice z h, F p ∂round

theorem height_ae_ne (z : Center) (h : ℝ) : ∀ᵐ p ∂round, height z p ≠ h := by
  have full : slice z (-1) = univ := eq_univ_of_forall fun x => (height_bounds z x).1
  have law := map_slice z (le_refl (-1:ℝ))
  rw [full, Measure.restrict_univ] at law
  simp only [ae_iff, ne_eq, not_not]
  change round (height z ⁻¹' {h}) = 0
  rw [← Measure.map_apply (height_cont z).measurable (measurableSet_singleton h), law,
    Measure.smul_apply, measure_singleton, smul_zero]

theorem sliceMass_cont (z : Center) {F : Center → ℝ} (cF : Continuous F) :
    Continuous (sliceMass z F) := by
  have eq : sliceMass z F = fun h => ∫ p, (slice z h).indicator F p ∂round := by
    funext h
    rw [sliceMass, integral_indicator (slice_meas z h)]
  rw [eq, continuous_iff_continuousAt]
  intro h
  refine continuousAt_of_dominated (F := fun r => (slice z r).indicator F)
    (Eventually.of_forall fun r => (cF.measurable.indicator (slice_meas z r)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun p => norm_indicator_le_norm_self F p)
    (Spherical.integrable cF).norm ?_
  filter_upwards [height_ae_ne z h] with p hp
  rcases lt_or_gt_of_ne hp with lt | gt
  · refine (show ContinuousAt (fun _ : ℝ => (0:ℝ)) h from continuousAt_const).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds lt] with r hr
    exact indicator_of_notMem (show p ∉ slice z r from not_le.mpr hr) _
  · refine (show ContinuousAt (fun _ : ℝ => F p) h from continuousAt_const).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds gt] with r hr
    exact indicator_of_mem (show p ∈ slice z r from (show r < height z p from hr).le) _

theorem layer_pair (z : Center) {F : Center → ℝ} (cF : Continuous F) {g : ℝ → ℝ}
    (cg : Continuous g) :
    (∫ p, F p * (∫ h in (-1:ℝ)..height z p, g h) ∂round) =
      ∫ h in (-1:ℝ)..1, sliceMass z F h * g h := by
  let s := {q : Center × ℝ | q.2 ≤ height z q.1}
  have ms : MeasurableSet s :=
    (isClosed_le continuous_snd ((height_cont z).comp continuous_fst)).measurableSet
  let K := fun p h => s.indicator (fun q => F q.1 * g q.2) (p,h)
  have ig : IntegrableOn g (Ioc (-1:ℝ) 1) :=
    (cg.intervalIntegrable (-1) 1).1
  have prod : Integrable (Function.uncurry K) (round.prod (volume.restrict (Ioc (-1:ℝ) 1))) :=
    ((Spherical.integrable cF).mul_prod ig).indicator ms
  have left (p : Center) :
      (∫ h in Ioc (-1:ℝ) 1, K p h) = F p * ∫ h in (-1:ℝ)..height z p, g h := by
    have b := height_bounds z p
    change (∫ h in Ioc (-1:ℝ) 1, (Iic (height z p)).indicator (fun y => F p * g y) h) = _
    rw [setIntegral_indicator measurableSet_Iic, inter_comm, Iic_inter_Ioc_of_le b.2,
      integral_const_mul, intervalIntegral.integral_of_le b.1]
  have right (h : ℝ) : (∫ p, K p h ∂round) = sliceMass z F h * g h := by
    rw [sliceMass, ← integral_mul_const, ← integral_indicator (slice_meas z h)]
    rfl
  have eq := integral_integral_swap prod
  simp_rw [left, right] at eq
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact eq

end Thomson.DyadicGeo

