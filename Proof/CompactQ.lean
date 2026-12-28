module

public import EmailRates

@[expose] public section

/-!
# Compact correction for the truncation of the planar deficit

The one-dimensional transform uses the convention exp(-i u x). Its
cosine integral proves continuity at zero as well as the small-frequency
lower bound. The angular symbol has the extra factor 1/(2π) of the
radial convention. This file does not assume any numerical Fourier data.
-/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory

def qHat (u : ℝ) : ℝ := if u = 0 then 2/3 else 4*(1-sin u/u)/u^2

theorem qHat_zero : qHat 0 = 2/3 := by simp [qHat]

private def profile (u x : ℝ) := 2*(1-x)^2*cos (u*x)

private theorem profile_cont (u : ℝ) : Continuous (profile u) := by
  unfold profile
  fun_prop

private theorem zero_integral : (∫ x in (0:ℝ)..1, profile 0 x) = 2/3 := by
  have deriv (x : ℝ) :
      HasDerivAt (fun y => (-2/3:ℝ)*(1-y)^3) (profile 0 x) x := by
    apply ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).pow 3).const_mul _).congr_deriv
    simp [profile]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x)
    ((profile_cont 0).intervalIntegrable _ _)]
  norm_num

private def primitive (u x : ℝ) :=
  (2*u^2*(1-x)^2*sin (u*x) - 4*u*(1-x)*cos (u*x) - 4*sin (u*x))/u^3

private theorem deriv_primitive {u : ℝ} (hu : u ≠ 0) (x : ℝ) :
    HasDerivAt (primitive u) (profile u x) x := by
  have h := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)
  have du := (hasDerivAt_id' x).const_mul u
  have a := ((h.pow 2).const_mul (2*u^2)).mul du.sin
  have b := (h.const_mul (4*u)).mul du.cos
  apply (((a.sub b).sub (du.sin.const_mul 4)).div_const (u^3)).congr_deriv
  unfold profile
  simp only [Pi.sub_apply, Pi.pow_apply]
  field_simp
  ring

/-- Fold the even transform of (1-|x|)₊² about zero. -/
theorem qHat_integral (u : ℝ) :
    qHat u = ∫ x in (0:ℝ)..1, 2*(1-x)^2*cos (u*x) := by
  change qHat u = ∫ x in (0:ℝ)..1, profile u x
  by_cases hu : u = 0
  · rw [hu, qHat_zero, zero_integral]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_primitive hu x)
    ((profile_cont u).intervalIntegrable _ _), qHat, ite_eq_right hu]
  simp [primitive]
  field_simp
  ring

theorem qHat_continuous : Continuous qHat := by
  rw [show qHat = fun u => ∫ x in (0:ℝ)..1, profile u x from funext qHat_integral]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry profile
  fun_prop

private def minor (x : ℝ) := 2*(1-x)^2*(1-2*x^2)

private theorem minor_integral : (∫ x in (0:ℝ)..1, minor x) = 8/15 := by
  have deriv (x : ℝ) : HasDerivAt
      (fun y => 2*y - 2*y^2 - 2/3*y^3 + 2*y^4 - 4/5*y^5) (minor x) x := by
    have h := hasDerivAt_id' x
    have a := (h.const_mul 2).sub ((h.pow 2).const_mul 2)
    have b := (a.sub ((h.pow 3).const_mul (2/3))).add ((h.pow 4).const_mul 2)
    apply (b.sub ((h.pow 5).const_mul (4/5))).congr_deriv
    unfold minor
    ring
  have c : Continuous minor := by unfold minor; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x)
    (c.intervalIntegrable _ _)]
  norm_num

theorem qHat_small {u : ℝ} (small : u^2 ≤ 4) : 8/15 ≤ qHat u := by
  rw [qHat_integral, ← minor_integral]
  have c : Continuous minor := by unfold minor; fun_prop
  apply intervalIntegral.integral_mono_on zero_le_one (c.intervalIntegrable _ _)
    ((profile_cont u).intervalIntegrable _ _)
  intro x _
  unfold minor profile
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg x)]

theorem qHat_lower (u : ℝ) : 1 / (3*(1+u^2)) ≤ qHat u := by
  by_cases small : u^2 ≤ 4
  · apply le_trans _ (qHat_small small)
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg u]
  have hu : u ≠ 0 := by rintro rfl; norm_num at small
  have large : 2 ≤ |u| := by nlinarith only [small, sq_abs u, abs_nonneg u]
  have bound : sin u / u ≤ 1/2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_div, div_le_div_iff₀ (abs_pos.mpr hu) (by norm_num)]
    linarith only [large,Real.abs_sin_le_one u]
  rw [qHat, ite_eq_right hu]
  calc
    _ ≤ 2 / u^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [sq_nonneg u]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [bound]) (sq_nonneg _)

def Qsymbol (s : ℝ) :=
  (∫ t in (0:ℝ)..1, qHat (s*cos (2*π*t))*qHat (s*sin (2*π*t))) / (2*π)

theorem angular_lower (s t : ℝ) :
    1/(9*(1+s^2)^2) ≤ qHat (s*cos t)*qHat (s*sin t) := by
  have low (x : ℝ) (hx : x^2 ≤ 1) : 1/(3*(1+s^2)) ≤ qHat (s*x) := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (qHat_lower _)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg s)]
  have hc := low (cos t) (Real.cos_sq_le_one _)
  have hs := low (sin t) (Real.sin_sq_le_one _)
  apply le_trans _ (mul_le_mul hc hs (by positivity) ((by positivity : (0:ℝ) ≤ 1/(3*(1+s^2))).trans hc))
  exact le_of_eq (by field_simp; norm_num)

theorem symbol_lower (s : ℝ) : 1/(60*(1+s^2)^2) ≤ Qsymbol s := by
  have c : Continuous (fun t => qHat (s*cos (2*π*t))*qHat (s*sin (2*π*t))) :=
    (qHat_continuous.comp (by fun_prop : Continuous (fun t => s*cos (2*π*t)))).mul
      (qHat_continuous.comp (by fun_prop : Continuous (fun t => s*sin (2*π*t))))
  have avg := intervalIntegral.integral_mono_on zero_le_one
    (continuous_const.intervalIntegrable _ _) (c.intervalIntegrable (μ := volume) _ _)
    (fun t _ => angular_lower s (2*π*t))
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at avg
  unfold Qsymbol
  refine le_trans ?_ (div_le_div_of_nonneg_right avg (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (sq_nonneg (1+s^2)),
    sq_nonneg (1+s^2)]

end Thomson.Email
