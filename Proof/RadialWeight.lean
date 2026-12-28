module

public import RadialBounds

@[expose] public section

/-! The normalization factor of the Gaussian pair is integrable in
the square-root parameter. Rewriting the reciprocal removes the
apparent singularity at a zero of the exponent. -/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory

def waveWeight (q u : ℝ) := (q * waveZ (u^2) * Real.exp (1 / waveZ (u^2)))⁻¹

private def waveRate (a : ℝ) := π * (a/(√3/2) - 17/50)

private theorem waveWeight_formula (q u : ℝ) :
    waveWeight q u = q⁻¹ * waveRate (u^2) * exp (-(waveRate (u^2))) := by
  simp only [waveWeight, waveZ, waveRate, one_div, inv_inv, mul_inv, exp_neg]

theorem waveWeight_pos {q u : ℝ} (hq : 0 < q) (hu : 1 < u) :
    0 < waveWeight q u := by
  have hz : 0 < waveZ (u^2) := waveZ_pos (one_le_pow₀ hu.le)
  unfold waveWeight
  positivity

theorem waveWeight_meas (q : ℝ) : Measurable (waveWeight q) := by
  have eq : waveWeight q = fun u => q⁻¹ * waveRate (u^2) * exp (-(waveRate (u^2))) :=
    funext (waveWeight_formula q)
  rw [eq]
  apply Continuous.measurable
  unfold waveRate
  fun_prop

private theorem waveRate_bounds {a : ℝ} (ha : 1 ≤ a) :
    a ≤ waveRate a ∧ waveRate a ≤ 8*a := by
  have pa : 0 ≤ a := zero_le_one.trans ha
  have r₁ : (1:ℝ) ≤ √3 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have r₂ : √3 ≤ (2:ℝ) := by rw [sqrt_le_iff]; norm_num
  have lo : a ≤ a/(√3/2) := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right pa (by linarith only [r₂])
  have hi : a/(√3/2) ≤ 2*a := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left r₁ pa]
  have pos : 0 ≤ a/(√3/2) - 17/50 := by linarith only [ha,lo]
  unfold waveRate
  constructor
  · linarith only [ha,lo,mul_le_mul_of_nonneg_right pi_gt_three.le pos]
  · linarith only [hi,mul_le_mul_of_nonneg_right pi_lt_four.le pos]

theorem waveWeight_int {q : ℝ} (hq : 0 < q) :
    IntegrableOn (waveWeight q) (Ioi 1) := by
  have ig : Integrable (fun u : ℝ => u^2 * exp (-1*u^2)) := by
    simpa only [rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (by norm_num : (-1:ℝ) < 2)
  have major : IntegrableOn (fun u : ℝ => (8/q) * (u^2 * exp (-1*u^2))) (Ioi 1) :=
    (ig.const_mul (8/q)).integrableOn
  refine Integrable.mono' major (waveWeight_meas q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨lo,hi⟩ := waveRate_bounds (a := u^2) (one_le_pow₀ (mem_Ioi.mp hu).le)
  rw [Real.norm_eq_abs, abs_of_pos (waveWeight_pos hq hu), waveWeight_formula]
  calc
    _ ≤ q⁻¹ * (8*u^2) * exp (-1*u^2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity))
        (exp_le_exp.mpr (by linarith only [lo])) (exp_pos _).le (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

end Thomson.Email
