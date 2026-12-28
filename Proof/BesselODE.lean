module

public import HankelPlane

@[expose] public section

/-!
# The order-zero Bessel equation from the one-turn angular integral
Jone here denotes the derivative of Jzero. The derivative of each
integrand is justified by a uniformly bounded family of secant slopes.
-/
noncomputable section
namespace Thomson.Email
open Real Filter MeasureTheory Set Topology

def Jone (u : ℝ) := ∫ t in (0:ℝ)..1, -cos (2*π*t) * sin (u*cos (2*π*t))

private def F0 (u t : ℝ) := cos (u*cos (2*π*t))
private def F1 (u t : ℝ) := -cos (2*π*t) * sin (u*cos (2*π*t))
private def F2 (u t : ℝ) := -(cos (2*π*t))^2 * cos (u*cos (2*π*t))

private theorem average_deriv {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {u : ℝ}
    (cont : ∀ v, Continuous (F v))
    (lip : ∀ v t, |F v t - F u t| ≤ |v-u|)
    (d : ∀ t, HasDerivAt (fun x => F x t) (G t) u) :
    HasDerivAt (fun v => ∫ t in (0:ℝ)..1, F v t) (∫ t in (0:ℝ)..1, G t) u := by
  let q (v t : ℝ) := (F v t - F u t)/(v-u)
  have cv : Tendsto (fun v => ∫ t in (0:ℝ)..1, q v t) (𝓝[≠] u)
      (𝓝 (∫ t in (0:ℝ)..1, G t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun v =>
        (((cont v).sub (cont u)).div_const (v-u)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have nz : v ≠ u := hv
      filter_upwards with t _
      unfold q
      rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr nz)),one_mul]
      exact lip v t
    · exact intervalIntegrable_const
    · filter_upwards with t _
      apply (hasDerivAt_iff_tendsto_slope.mp (d t)).congr'
      exact Eventually.of_forall fun v => slope_def_field _ _ v
  rw [hasDerivAt_iff_tendsto_slope]
  apply cv.congr'
  filter_upwards with v
  rw [slope_def_field]
  unfold q
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((cont v).intervalIntegrable _ _) ((cont u).intervalIntegrable _ _)]

private theorem cos_product (x y t : ℝ) :
    |x*cos t-y*cos t| ≤ |x-y| := by
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem Jzero_deriv (u : ℝ) : HasDerivAt Jzero (Jone u) u := by
  apply average_deriv (F := F0) (G := F1 u)
  · intro v; unfold F0; fun_prop
  · intro v t
    exact (Real.abs_cos_sub_cos_le _ _).trans (cos_product _ _ _)
  · intro t
    apply ((hasDerivAt_id' u).mul_const (cos (2*π*t))).cos.congr_deriv
    unfold F1
    ring

theorem Jone_bound (u : ℝ) : ‖Jone u‖ ≤ 1 := by
  have h (t : ℝ) : ‖F1 u t‖ ≤ 1 := by
    rw [F1,Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _)
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := F1 u) (fun t _ => h t))
  norm_num

private theorem second_deriv (u : ℝ) :
    HasDerivAt Jone (∫ t in (0:ℝ)..1, F2 u t) u := by
  apply average_deriv (F := F1) (G := F2 u)
  · intro v; unfold F1; fun_prop
  · intro v t
    unfold F1
    rw [← mul_sub,abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
      ((Real.abs_sin_sub_sin_le _ _).trans (cos_product _ _ _))
  · intro t
    apply (((hasDerivAt_id' u).mul_const (cos (2*π*t))).sin.const_mul
      (-cos (2*π*t))).congr_deriv
    unfold F2
    ring

private theorem angular_deriv (u t : ℝ) :
    HasDerivAt (fun x => sin (2*π*x)*sin (u*cos (2*π*x)))
      ((-2*π)*(F1 u t + u*(F0 u t + F2 u t))) t := by
  have e := (hasDerivAt_id' t).const_mul (2*π)
  apply (e.sin.mul ((e.cos.const_mul u).sin)).congr_deriv
  unfold F0 F1 F2
  linear_combination -2*π*u*cos (u*cos (2*π*t)) * sin_sq_add_cos_sq (2*π*t)

theorem Jone_deriv {u : ℝ} (hu : 0 < u) : HasDerivAt Jone (-Jzero u - Jone u/u) u := by
  have c0 : Continuous (F0 u) := by unfold F0; fun_prop
  have c1 : Continuous (F1 u) := by unfold F1; fun_prop
  have c2 : Continuous (F2 u) := by unfold F2; fun_prop
  have ec : Continuous (fun t => u*(F0 u t + F2 u t)) := continuous_const.mul (c0.add c2)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => angular_deriv u t)
    ((continuous_const.mul (c1.add ec)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (c1.intervalIntegrable _ _) (ec.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (c0.intervalIntegrable _ _) (c2.intervalIntegrable _ _)] at eq
  simp only [mul_one,sin_two_pi,mul_zero,sin_zero,zero_mul,sub_zero] at eq
  have nz : -2*π ≠ 0 := mul_ne_zero (by norm_num) pi_pos.ne'
  have ode := (mul_eq_zero.mp eq).resolve_left nz
  apply (second_deriv u).congr_deriv
  change _ = -(∫ t in (0:ℝ)..1, F0 u t) - (∫ t in (0:ℝ)..1, F1 u t) / u
  field_simp
  linarith only [ode]

end Thomson.Email
