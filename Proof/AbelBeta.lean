module

public import HankelPlane

@[expose] public section

/-!
# The elementary beta integral for two Abel kernels

The map t = a + (b-a) sin² θ is strictly increasing on the quarter
turn. Its derivative cancels both singular factors on the interior.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

def betaKernel (a b t : ℝ) := (√(t-a))⁻¹ * (√(b-t))⁻¹

private def betaPath (a b θ : ℝ) := a + (b-a)*(sin θ)^2
private def betaSpeed (a b θ : ℝ) := (b-a)*(2*sin θ*cos θ)

variable {a b : ℝ}

private theorem beta_strict (h : a < b) : StrictMonoOn (betaPath a b) (Icc 0 (π/2)) := by
  intro x hx y hy lt
  have inc : Icc 0 (π/2) ⊆ Icc (-(π/2)) (π/2) :=
    Icc_subset_Icc_left (neg_nonpos.mpr pi_div_two_pos.le)
  have sl := strictMonoOn_sin (inc hx) (inc hy) lt
  have nn := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (half_le_self pi_pos.le))
  have sq : (sin x)^2 < (sin y)^2 := by nlinarith only [sl,nn]
  exact add_lt_add_right (mul_lt_mul_of_pos_left sq (sub_pos.mpr h)) _

private theorem beta_image (h : a < b) : betaPath a b '' Ioo 0 (π/2) = Ioo a b := by
  have cont : Continuous (betaPath a b) := by unfold betaPath; fun_prop
  rw [cont.continuousOn.image_Ioo_of_strictMonoOn pi_div_two_pos.le (beta_strict h)]
  simp [betaPath]

private theorem beta_deriv (a b θ : ℝ) (_ : θ ∈ Ioo 0 (π/2)) :
    HasDerivWithinAt (betaPath a b) (betaSpeed a b θ) (Ioo 0 (π/2)) θ := by
  apply HasDerivAt.hasDerivWithinAt
  apply ((((hasDerivAt_sin θ).pow 2).const_mul (b-a)).const_add a).congr_deriv
  norm_num [betaSpeed]

private theorem beta_cancel (h : a < b) :
    EqOn (fun θ => |betaSpeed a b θ| • betaKernel a b (betaPath a b θ))
      (fun _ => (2:ℝ)) (Ioo 0 (π/2)) := by
  intro θ ht
  have hp := sub_pos.mpr h
  have sp := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le (half_le_self pi_pos.le))
  have cp := cos_pos_of_mem_Ioo
    (show θ ∈ Ioo (-(π/2)) (π/2) from ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ht.1,ht.2⟩)
  have left : betaPath a b θ - a = (b-a)*(sin θ)^2 := by unfold betaPath; ring
  have right : b - betaPath a b θ = (b-a)*(cos θ)^2 := by
    unfold betaPath
    linear_combination -(b-a)*sin_sq_add_cos_sq θ
  dsimp only
  rw [smul_eq_mul,abs_of_pos (show 0 < betaSpeed a b θ by unfold betaSpeed; positivity),
    betaKernel,left,right,sqrt_mul hp.le,sqrt_mul hp.le,sqrt_sq sp.le,sqrt_sq cp.le,betaSpeed]
  field_simp
  rw [sq_sqrt hp.le]

theorem beta_integral (h : a < b) : (∫ t in Ioo a b, betaKernel a b t) = π := by
  rw [← beta_image h,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (beta_deriv a b) ((beta_strict h).injOn.mono Ioo_subset_Icc_self),
    setIntegral_congr_fun measurableSet_Ioo (beta_cancel h),setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le pi_div_two_pos.le,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem beta_integrable (h : a < b) : IntegrableOn (betaKernel a b) (Ioo a b) := by
  rw [← beta_image h,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (beta_deriv a b) ((beta_strict h).injOn.mono Ioo_subset_Icc_self),
    integrableOn_congr_fun (beta_cancel h) measurableSet_Ioo]
  exact integrableOn_const measure_Ioo_lt_top.ne

end Thomson.Email
