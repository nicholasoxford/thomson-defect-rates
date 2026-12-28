module

public import GaussCore
public import JetCauchy

@[expose] public section

/-!
# Holomorphic extension of the Gaussian core at large radii

A ball of radius two gives a single integrable majorant for the complex
derivative. On its unit circle the same estimate splits off a factor
independent of the integration variable.
-/
noncomputable section
namespace Thomson.Email
open Filter MeasureTheory Real Metric Topology Set

namespace CoreExtension

private def G (z : ℂ) (u : ℝ) := Complex.exp (-(z^2/4)*(u:ℂ)^2)
private def G' (z : ℂ) (u : ℝ) := G z u * (-(z/2)*(u:ℂ)^2)
private def F (z : ℂ) := ((1/√π : ℝ) : ℂ) * ∫ u in Ioi (1:ℝ), G z u

private theorem real_F (r : ℝ) : (F r).re = core r := by
  have eq (u : ℝ) : G r u = (exp (-(u^2*r^2/4)) : ℝ) := by
    rw [G,Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  unfold F
  simp_rw [eq]
  rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

private theorem deriv_G (z : ℂ) (u : ℝ) :
    HasDerivAt (fun w => G w u) (G' z u) z := by
  apply (((((hasDerivAt_id' z).pow 2).div_const 4).neg.mul_const ((u:ℂ)^2)).cexp).congr_deriv
  unfold G' G
  simp only [Pi.pow_apply,Pi.neg_apply]
  ring

private theorem norm_G (z : ℂ) (u : ℝ) :
    ‖G z u‖ = exp (-(z^2/4).re * u^2) := by
  rw [G,Complex.norm_exp,← Complex.ofReal_pow,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

variable {r : ℝ} {z : ℂ}

private theorem real_lower (hr : 8 ≤ r) (hz : z ∈ ball (r:ℂ) 2) :
    r^2/16 ≤ (z^2/4).re := by
  rw [mem_ball,dist_eq_norm] at hz
  have re := (Complex.abs_re_le_norm _).trans hz.le
  have im := (Complex.abs_im_le_norm _).trans hz.le
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at re
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_le] at im
  have h1 : (r-2)^2 ≤ z.re^2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have h2 : z.im^2 ≤ 4 := by nlinarith only [im.1,im.2]
  rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    pow_two z,Complex.mul_re]
  nlinarith only [hr,h1,h2]

private theorem deriv_bound (hr : 8 ≤ r) (hz : z ∈ ball (r:ℂ) 2) (u : ℝ) :
    ‖G' z u‖ ≤ ((r+2)/2)*(u^2 * exp (-1*u^2)) := by
  have ge : 1 ≤ (z^2/4).re := by nlinarith [real_lower hr hz]
  have h1 : ‖G z u‖ ≤ exp (-1*u^2) := by
    rw [norm_G,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg ge) (sq_nonneg _)
  have h2 : ‖z‖ ≤ r+2 := by
    rw [mem_ball,dist_eq_norm] at hz
    have le := norm_le_norm_sub_add z (r:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ r)] at le
    linarith
  rw [G',norm_mul,norm_mul,norm_neg,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Complex.norm_two]
  calc
    _ ≤ exp (-1*u^2) * (((r+2)/2) * u^2) := by gcongr
    _ = _ := by ring

private theorem holomorphic (hr : 8 ≤ r) :
    DiffContOnCl ℂ F (ball (r:ℂ) 1) := by
  have ig : Integrable (fun u : ℝ => u^2 * exp (-1*u^2)) := by
    simpa only [rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (by norm_num : (-1:ℝ) < 2)
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hz2 : z ∈ ball (r:ℂ) 2 :=
    closedBall_subset_ball (by norm_num : (1:ℝ) < 2) (closure_ball_subset_closedBall hz)
  have ge : 0 < (z^2/4).re := by nlinarith [real_lower hr hz2]
  have der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (μ := volume.restrict (Ioi (1:ℝ)))
    (isOpen_ball.mem_nhds hz2)
    (Eventually.of_forall fun w => (show Continuous (G w) by unfold G; fun_prop).aestronglyMeasurable)
    (integrable_cexp_neg_mul_sq ge).integrableOn
    (show Continuous (G' z) by unfold G' G; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun u w hw => deriv_bound hr hw u)
    (ig.const_mul ((r+2)/2)).integrableOn
    (ae_of_all _ fun u w _ => deriv_G w u)
  exact (der.2.const_mul ((1/√π : ℝ) : ℂ)).differentiableAt.differentiableWithinAt

private theorem sphere_bound (hr : 8 ≤ r) (hz : z ∈ sphere (r:ℂ) 1) :
    ‖F z‖ ≤ 1 * exp (-(1/32)*r^2) := by
  have hz2 : z ∈ ball (r:ℂ) 2 := by
    rw [mem_ball,mem_sphere.mp hz]; norm_num
  have lo := real_lower hr hz2
  have bound (u : ℝ) (hu : u ∈ Ioi (1:ℝ)) :
      ‖G z u‖ ≤ exp (-(1/32)*r^2) * exp (-1*u^2) := by
    rw [norm_G,← exp_add,exp_le_exp]
    have h1 : 1 ≤ u^2 := by nlinarith [show 1 < u from hu]
    have h2 : 1 ≤ r^2/32 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg u),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg u),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]
  have ig := integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have h := norm_integral_le_of_norm_le
    ((ig.const_mul (exp (-(1/32)*r^2))).integrableOn (s := Ioi (1:ℝ)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ bound))
  rw [integral_const_mul] at h
  have total := setIntegral_le_integral (s := Ioi (1:ℝ)) ig
    (ae_of_all _ fun _ => (Real.exp_pos _).le)
  rw [integral_gaussian,div_one] at total
  rw [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/√π)]
  calc
    _ ≤ (1/√π) * (exp (-(1/32)*r^2) * √π) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h.trans (mul_le_mul_of_nonneg_left total (exp_pos _).le)
    _ = _ := by field_simp

end CoreExtension
open CoreExtension

theorem core_extension : GaussianExtension core := by
  refine ⟨F,1,1/32,zero_lt_one,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℝ)] with r hr
  exact ⟨real_F r, holomorphic hr, fun _ hz => sphere_bound hr hz⟩

end Thomson.Email
