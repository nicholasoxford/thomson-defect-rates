module

public import HankelPlane
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
# Gaussian core and its reciprocal symmetry

The Gaussian half-line integral evaluates the pole. Its complement on
[0,1] is continuous even at radius zero. Taking reciprocals identifies
that same complement at radius 2s with the transformed tail.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

def core (r : ℝ) := (1/√π) * ∫ u in Ioi (1:ℝ), exp (-(u^2*r^2/4))

theorem core_full_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : ℝ => exp (-(u^2*r^2/4))) := by
  have eq (u : ℝ) : -(u^2*r^2/4) = -((r/2)^2)*u^2 := by ring
  simp_rw [eq]
  exact integrable_exp_neg_mul_sq (by positivity)

theorem core_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => exp (-(u^2*r^2/4))) (Ioi 1) :=
  (core_full_integrable hr).integrableOn

theorem core_full {r : ℝ} (hr : 0 < r) :
    (1/√π) * (∫ u in Ioi (0:ℝ), exp (-(u^2*r^2/4))) = 1/r := by
  have eq (u : ℝ) : -(u^2*r^2/4) = -((r/2)^2)*u^2 := by ring
  simp_rw [eq]
  rw [integral_gaussian_Ioi,Real.sqrt_div pi_pos.le,Real.sqrt_sq (by positivity)]
  field_simp

theorem core_complement {r : ℝ} (hr : 0 < r) :
    1/r - core r = (1/√π) * ∫ u in (0:ℝ)..1, exp (-(u^2*r^2/4)) := by
  rw [intervalIntegral.integral_of_le zero_le_one,← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (core_full_integrable hr).integrableOn
      (Ioi_subset_Ioi zero_le_one),mul_sub,core_full hr]
  rfl

theorem core_origin : Tendsto (fun r : ℝ => 1/r - core r) (𝓝[>] 0) (𝓝 (1/√π)) := by
  let F := fun r : ℝ => ∫ u in (0:ℝ)..1, exp (-(u^2*r^2/4))
  have hc : Continuous F := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := (0:ℝ)) (s := fun _ : ℝ => (1:ℝ))
      (f := fun r u => exp (-(u^2*r^2/4))) _ continuous_const
    unfold Function.uncurry
    fun_prop
  have hzero : F 0 = 1 := by simp [F]
  have lim : Tendsto F (𝓝[>] 0) (𝓝 1) := hzero ▸ (hc.continuousWithinAt)
  have h : Tendsto (fun r => (1/√π)*F r) (𝓝[>] 0) (𝓝 (1/√π)) := by
    simpa only [mul_one] using lim.const_mul (1/√π)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (core_complement hr).symm

theorem core_reciprocal (s : ℝ) :
    (∫ u in Ioi (1:ℝ), exp (-(s^2/u^2)) / (u^2/2)) =
      2 * ∫ u in (0:ℝ)..1, exp (-(u^2*(2*s)^2/4)) := by
  have image : (fun u : ℝ => u⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [image_inv_eq_inv,inv_Ioi₀ zero_lt_one,inv_one]
  have deriv (u : ℝ) (hu : u ∈ Ioi (1:ℝ)) :
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(u^2)⁻¹) (Ioi 1) u :=
    (hasDerivAt_inv (zero_lt_one.trans hu).ne').hasDerivWithinAt
  rw [intervalIntegral.integral_of_le zero_le_one,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi deriv
      inv_injective.injOn,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hp : 0 < u := zero_lt_one.trans hu
  dsimp only
  rw [smul_eq_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (u^2)⁻¹)]
  rw [show u⁻¹^2*(2*s)^2/4 = s^2/u^2 by field_simp; ring]
  field_simp

theorem core_reflect {s : ℝ} (hs : 0 < s) :
    1 - s*((1/√π) * ∫ u in Ioi (1:ℝ), exp (-(s^2/u^2)) / (u^2/2)) =
      2*s*core (2*s) := by
  rw [core_reciprocal, mul_left_comm (1/√π) 2,← core_complement (by positivity)]
  field_simp
  ring

end Thomson.Email
