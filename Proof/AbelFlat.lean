module

public import HankelPlane

@[expose] public section

/-!
# Flat Abel kernel

The substitution u = y sin t cancels the singularity on the open
quarter-circle. For the cosine kernel the result is a quarter of the
angular integral defining the Bessel function.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

namespace Flat

variable {y : ℝ}

private theorem mono (hy : 0 < y) :
    StrictMonoOn (fun t => y*sin t) (Icc 0 (π/2)) := by
  have sub : Icc 0 (π/2) ⊆ Icc (-(π/2)) (π/2) :=
    Icc_subset_Icc (by linarith [pi_pos]) le_rfl
  intro a ha b hb hab
  exact mul_lt_mul_of_pos_left (strictMonoOn_sin (sub ha) (sub hb) hab) hy

private theorem image (hy : 0 < y) :
    (fun t => y*sin t) '' Ioo 0 (π/2) = Ioo 0 y := by
  have ct : Continuous (fun t => y*sin t) := by fun_prop
  simpa only [sin_zero,mul_zero,sin_pi_div_two,mul_one] using
    ct.continuousOn.image_Ioo_of_strictMonoOn (by positivity) (mono hy)

private theorem deriv (y : ℝ) (t : ℝ) (_ : t ∈ Ioo 0 (π/2)) :
    HasDerivWithinAt (fun t => y*sin t) (y*cos t) (Ioo 0 (π/2)) t :=
  ((hasDerivAt_sin t).const_mul y).hasDerivWithinAt

private theorem cancel (hy : 0 < y) (F : ℝ → ℝ) :
    EqOn (fun t => |y*cos t| • (F (y*sin t) / √(y^2-(y*sin t)^2)))
      (fun t => F (y*sin t)) (Ioo 0 (π/2)) := by
  intro t ht
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have hp : 0 < y*cos t := mul_pos hy hc
  have eq : y^2 - (y*sin t)^2 = (y*cos t)^2 := by
    rw [mul_pow,mul_pow]
    linear_combination -y^2 * sin_sq_add_cos_sq t
  dsimp only
  rw [smul_eq_mul,eq,sqrt_sq hp.le,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']

end Flat

theorem flat_change {y : ℝ} (hy : 0 < y) (F : ℝ → ℝ) :
    (∫ u in Ioo 0 y, F u / √(y^2-u^2)) = (∫ t in (0:ℝ)..(π/2), F (y*sin t)) := by
  rw [← Flat.image hy,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (Flat.deriv y) ((Flat.mono hy).injOn.mono Ioo_subset_Icc_self),
    intervalIntegral.integral_of_le (by positivity),← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo (Flat.cancel hy F)

theorem flat_integrable {y : ℝ} (hy : 0 < y) {F : ℝ → ℝ} (c : Continuous F) :
    IntegrableOn (fun u => F u / √(y^2-u^2)) (Ioo 0 y) := by
  rw [← Flat.image hy,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (Flat.deriv y) ((Flat.mono hy).injOn.mono Ioo_subset_Icc_self)]
  have ct : Continuous (fun t => F (y*sin t)) := by fun_prop
  exact (ct.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (Flat.cancel hy F).symm measurableSet_Ioo

theorem quarter_bessel (v : ℝ) :
    (∫ t in (0:ℝ)..(π/2), cos (v*sin t)) = π/2 * Jzero v := by
  let f (t : ℝ) := cos (v*cos t)
  have int (a b : ℝ) : IntervalIntegrable f volume a b :=
    (show Continuous f by unfold f; fun_prop).intervalIntegrable _ _
  have q := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) f (π/2)
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) f π
  have p := intervalIntegral.integral_comp_add_right (a := 0) (b := π) f π
  have turn := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f
    (by positivity : (2:ℝ)*π ≠ 0)
  have q' (t : ℝ) : f (π/2-t) = cos (v*sin t) := by unfold f; rw [cos_pi_div_two_sub]
  have h' (t : ℝ) : f (π-t) = f t := by unfold f; rw [cos_pi_sub,mul_neg,cos_neg]
  have p' (t : ℝ) : f (t+π) = f t := by unfold f; rw [cos_add_pi,mul_neg,cos_neg]
  simp_rw [q',sub_self,sub_zero] at q
  simp_rw [h',show π-π/2 = π/2 by ring,sub_zero] at h
  simp_rw [p',zero_add,show π+π = 2*π by ring] at p
  rw [mul_zero,mul_one,smul_eq_mul] at turn
  change Jzero v = _ at turn
  rw [q,turn,← intervalIntegral.integral_add_adjacent_intervals (int 0 π) (int _ (2*π)),
    ← p,← intervalIntegral.integral_add_adjacent_intervals (int 0 (π/2)) (int _ π),← h]
  field_simp
  ring

theorem flat_bessel {y : ℝ} (hy : 0 < y) (s : ℝ) :
    (∫ u in Ioo 0 y, cos (s*u) / √(y^2-u^2)) = π/2 * Jzero (s*y) := by
  rw [flat_change hy (fun u => cos (s*u))]
  simp_rw [← mul_assoc s y]
  exact quarter_bessel (s*y)

end Thomson.Email
