module

public import AbelCurve

@[expose] public section

/-!
# Cancellation of the inverse-arc pole

The numerator of the difference after multiplication by y is a
differentiable function of y² which vanishes at zero. The difference
itself is therefore y times a convergent difference quotient.
-/
noncomputable section
namespace Thomson.Email
open Real Filter Topology Set

private theorem square_quotient_zero {f : ℝ → ℝ}
    (d : DifferentiableAt ℝ f 0) (zero : f 0 = 0) :
    Tendsto (fun y : ℝ => f (y^2)/y) (𝓝[>] 0) (𝓝 0) := by
  have idlim : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have sq : Tendsto (fun y : ℝ => y^2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using idlim.pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 < y at hy
    exact (pow_pos hy 2).ne'
  have q := (hasDerivAt_iff_tendsto_slope.mp d.hasDerivAt).comp sq
  have e := idlim.mul q
  rw [zero_mul] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  simp only [Function.comp_apply,slope_def_field,zero,sub_zero]
  field_simp

theorem psi_arcSlope {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (small : h^2*y^2 < 4) :
    psi h y = y * (arcSlope h (y^2) * √(1-h^2*y^2/4)) := by
  have pos : 0 < √(1-h^2*y^2/4) := sqrt_pos.mpr (by linarith)
  rw [arcSlope_eq hh (pow_pos hy 2) small,sqrt_sq hy.le]
  rw [div_mul_cancel₀ _ pos.ne',mul_div_cancel₀ _ hy.ne']

theorem arc_origin {h : ℝ} (hh : 0 < h) :
    Tendsto (fun y : ℝ => 1/y - √(arcSlope h (y^2)) / psi h y) (𝓝[>] 0) (𝓝 0) := by
  let f (t : ℝ) := 1 - √(arcSlope h t) / (arcSlope h t * √(1-h^2*t/4))
  have p : DifferentiableAt ℝ (arcSlope h) 0 :=
    (arcSlope_deriv (by simp : h^2*0 < 4)).differentiableAt
  have q : DifferentiableAt ℝ (fun t : ℝ => 1-h^2*t/4) 0 := by fun_prop
  have d : DifferentiableAt ℝ f 0 :=
    ((p.sqrt (by simp [arcSlope_zero])).div (p.mul (q.sqrt (by simp)))
      (by simp [arcSlope_zero])).const_sub 1
  have idlim : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lim : Tendsto (fun y : ℝ => h^2*y^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (idlim.pow 2).const_mul (h^2)
  apply (square_quotient_zero d (by simp [f,arcSlope_zero])).congr'
  filter_upwards [self_mem_nhdsWithin,lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 4))]
    with y hy small
  change 0 < y at hy
  change h^2*y^2 < 4 at small
  unfold f
  rw [psi_arcSlope hh hy small,sub_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Thomson.Email
