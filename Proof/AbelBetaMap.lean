module

public import AbelBeta

@[expose] public section

/-!
# Affine reparametrization of a weighted beta integral

The Jacobian cancels the square-root dilation of the two factors.
The integral formula and the integrability equivalence work for
arbitrary real-valued functions, without a continuity assumption.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter

variable {a b : ℝ}

theorem beta_scale (h : a < b) (t : ℝ) :
    (b-a) * betaKernel a b (a+t*(b-a)) = betaKernel 0 1 t := by
  have pos := sub_pos.mpr h
  have left : a+t*(b-a)-a = (b-a)*t := by ring
  have right : b-(a+t*(b-a)) = (b-a)*(1-t) := by ring
  unfold betaKernel
  rw [left,right,sqrt_mul pos.le,sqrt_mul pos.le,sub_zero]
  calc
    _ = ((b-a)*(√(b-a)*√(b-a))⁻¹) * ((√t)⁻¹ * (√(1-t))⁻¹) := by
      simp only [mul_inv_rev]
      ring
    _ = _ := by rw [mul_self_sqrt pos.le,mul_inv_cancel₀ pos.ne',one_mul]

private theorem beta_affine_strict (h : a < b) :
    StrictMonoOn (fun t : ℝ => a+t*(b-a)) (Icc 0 1) :=
  fun _ _ _ _ ht => add_lt_add_right (mul_lt_mul_of_pos_right ht (sub_pos.mpr h)) a

private theorem beta_affine_image (h : a < b) :
    (fun t : ℝ => a+t*(b-a)) '' Ioo 0 1 = Ioo a b := by
  have hc : Continuous (fun t : ℝ => a+t*(b-a)) := by fun_prop
  rw [hc.continuousOn.image_Ioo_of_strictMonoOn zero_le_one (beta_affine_strict h)]
  simp

private theorem beta_affine_deriv (a b t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ => a+x*(b-a)) (b-a) (Ioo 0 1) t := by
  apply HasDerivAt.hasDerivWithinAt
  exact (((hasDerivAt_id' t).mul_const (b-a)).const_add a).congr_deriv (one_mul _)

private theorem beta_affine_weight (h : a < b) (g : ℝ → ℝ) :
    EqOn (fun t => |b-a| • (betaKernel a b (a+t*(b-a)) * g (a+t*(b-a))))
      (fun t => betaKernel 0 1 t * g (a+t*(b-a))) (Ioo (0:ℝ) 1) := by
  intro t _
  dsimp only
  rw [smul_eq_mul,abs_of_pos (sub_pos.mpr h),← mul_assoc,beta_scale h]

theorem beta_map (h : a < b) (g : ℝ → ℝ) :
    (∫ x in Ioo a b, betaKernel a b x * g x) =
      ∫ t in Ioo (0:ℝ) 1, betaKernel 0 1 t * g (a+t*(b-a)) := by
  rw [← beta_affine_image h,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (beta_affine_deriv a b) ((beta_affine_strict h).injOn.mono Ioo_subset_Icc_self)]
  exact setIntegral_congr_fun measurableSet_Ioo (beta_affine_weight h g)

theorem beta_map_integrable_iff (h : a < b) (g : ℝ → ℝ) :
    IntegrableOn (fun x => betaKernel a b x * g x) (Ioo a b) ↔
      IntegrableOn (fun t => betaKernel 0 1 t * g (a+t*(b-a))) (Ioo (0:ℝ) 1) := by
  rw [← beta_affine_image h,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (beta_affine_deriv a b) ((beta_affine_strict h).injOn.mono Ioo_subset_Icc_self)]
  exact integrableOn_congr_fun (beta_affine_weight h g) measurableSet_Ioo

theorem beta_mul_integrable (h : a < b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun x => betaKernel a b x * g x) (Ioo a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Integrable.mul_bdd (c := C) (beta_integrable h)
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

theorem beta_map_one (h : a < b) :
    (∫ x in Ioo a b, betaKernel a b x * 1) = π := by
  rw [beta_map h (fun _ => 1)]
  simpa only [mul_one] using beta_integral (a := 0) (b := 1) zero_lt_one

end Thomson.Email
