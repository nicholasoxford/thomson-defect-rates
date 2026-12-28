module

public import HankelPlane
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

/-!
# Gaussian Hankel transform

Evaluate the planar Gaussian cosine transform twice, in Cartesian and polar
coordinates. The angular measure in `Jzero` is normalized to mass one.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

private theorem gauss_cos {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (∫ x : ℝ, exp (-a*x^2) * cos (s*x)) = √(π/a) * exp (-(s^2/(4*a))) := by
  have hb : 0 < (a : ℂ).re := ha
  have h := integral_re (integrable_cexp_quadratic hb (Complex.I * s) 0)
  have form (x : ℝ) : Complex.exp (-(a:ℂ) * (x:ℂ)^2 + Complex.I * s * x + 0) =
      Complex.exp (Complex.I * s * x) * Complex.exp (-(a:ℂ)*(x:ℂ)^2) := by
    rw [add_zero,add_comm,Complex.exp_add]
  simp_rw [form] at h
  rw [fourierIntegral_gaussian hb s] at h
  have hp : ((π:ℂ) / a) ^ (1 / 2 : ℂ) = (↑(√(π/a)) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  have he : Complex.exp (-(s:ℂ)^2 / (4*a)) = (↑(exp (-(s^2/(4*a)))) : ℂ) := by
    rw [← neg_div,Complex.ofReal_exp]
    push_cast
    rfl
  rw [hp,he,← Complex.ofReal_mul] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with x
  change _ = (Complex.exp (Complex.I * s * x) * Complex.exp (-(a:ℂ)*(x:ℂ)^2)).re
  have e : Complex.I * s * x = (↑(s*x):ℂ) * Complex.I := by push_cast; ring
  have f : -(a:ℂ)*(x:ℂ)^2 = ↑(-a*x^2) := by push_cast; rfl
  rw [e,f,← Complex.ofReal_exp,mul_comm (Complex.exp _),Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

private theorem gauss_cartesian {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (∫ p : ℝ × ℝ, exp (-(a*(p.1^2+p.2^2))) * cos (s*p.1)) =
      π/a * exp (-(s^2/(4*a))) := by
  rw [Measure.volume_eq_prod]
  calc
    _ = ∫ p : ℝ × ℝ, (exp (-a*p.1^2) * cos (s*p.1)) * exp (-a*p.2^2)
        ∂volume.prod volume := by
      apply integral_congr_ae
      filter_upwards with p
      rw [← neg_mul,mul_add,exp_add]
      ring
    _ = _ := by
      rw [integral_prod_mul (fun x : ℝ => exp (-a*x^2) * cos (s*x))
        (fun y : ℝ => exp (-a*y^2)), gauss_cos ha s, integral_gaussian,
        mul_right_comm,← sq,sq_sqrt (by positivity : 0 ≤ π/a)]

theorem Jzero_angular (u : ℝ) :
    (∫ θ in Ioo (-π) π, cos (u*cos θ)) = 2*π * Jzero u := by
  let f := fun θ => cos (u*cos θ)
  have shift (θ : ℝ) : f (θ + π) = f θ := by simp [f,cos_add_pi]
  have eq := intervalIntegral.integral_comp_add_right (a := -π) (b := π) f π
  simp only [shift, neg_add_cancel, ← two_mul] at eq
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
  change (∫ θ in (-π)..π, f θ) = 2*π * (∫ t in (0:ℝ)..1, f (2*π*t))
  have hp : 2*π ≠ 0 := by positivity
  rw [eq, intervalIntegral.integral_comp_mul_left f hp,smul_eq_mul,mul_zero,
    mul_one,mul_inv_cancel_left₀ hp]

theorem massFinite_gauss {a : ℝ} (ha : 0 < a) :
    massFinite (fun r => exp (-(a*r^2))) := by
  simp only [massFinite,← neg_mul]
  exact (integrable_mul_exp_neg_mul_sq ha).integrableOn

private def gaussPolar (a s : ℝ) (p : ℝ × ℝ) :=
  cos ((s*p.1)*cos p.2) * (p.1 * exp (-(a*p.1^2)))

private theorem gaussPolar_int {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IntegrableOn (gaussPolar a s) (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
  have ht : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-π) π) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hr := massFinite_gauss ha
  unfold massFinite IntegrableOn at hr
  unfold IntegrableOn at ht ⊢
  have h := hr.mul_prod ht
  simp only [mul_one] at h
  rw [← Measure.prod_restrict]
  refine Integrable.bdd_mul (c := 1) (f := fun p : ℝ × ℝ => cos ((s*p.1)*cos p.2))
    h (by fun_prop) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact abs_cos_le_one _

private theorem gauss_polar {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (∫ p : ℝ × ℝ, exp (-(a*(p.1^2+p.2^2))) * cos (s*p.1)) =
      2*π*hankel (fun r => exp (-(a*r^2))) s := by
  rw [← integral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, gaussPolar a s p ∂volume.prod volume := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      rintro ⟨r,θ⟩ _
      have norm : (r*cos θ)^2+(r*sin θ)^2 = r^2 := by
        rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
      simp only [polarCoord_symm_apply,smul_eq_mul,gaussPolar,norm,mul_assoc]
      ring
    _ = _ := by
      rw [setIntegral_prod _ (gaussPolar_int ha s),hankel,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      simp only [gaussPolar,integral_mul_const,Jzero_angular]
      ring

theorem hankel_gauss {a : ℝ} (ha : 0 < a) (s : ℝ) :
    hankel (fun r => Real.exp (-(a*r^2))) s = Real.exp (-(s^2/(4*a))) / (2*a) := by
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  rw [← gauss_polar ha,gauss_cartesian ha]
  field_simp

end Thomson.Email
