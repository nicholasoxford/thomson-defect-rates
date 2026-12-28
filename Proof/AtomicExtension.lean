module

public import AtomicProfile

@[expose] public section

/-!
# Complex extension of the integrated perturbation

Only measurability of each parameter section is needed. The derivative
sections are measurable by taking pointwise limits of complex slopes.
The Cauchy estimate on translated unit circles gives a common majorant
for differentiation on the open disk.
-/
noncomputable section
namespace Thomson.Email
open Filter MeasureTheory Real Metric Topology Set

namespace HolomorphicData

variable {F : ℝ → ℂ → ℂ} {μ : Measure ℝ}

/-- Slopes are measurable in the parameter even without joint continuity. -/
private theorem deriv_measurable
    (meas : ∀ z, Measurable (fun u => F u z))
    (dif : ∀ᵐ u ∂μ, Differentiable ℂ (F u)) (z : ℂ) :
    AEStronglyMeasurable (fun u => deriv (F u) z) μ := by
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
    (f := fun w u => (F u w - F u z)/(w-z))
  · intro w
    exact (((meas w).sub (meas z)).div measurable_const).aestronglyMeasurable
  · filter_upwards [dif] with u hu
    apply (hasDerivAt_iff_tendsto_slope.mp (hu z).hasDerivAt).congr'
    exact Eventually.of_forall (slope_def_field (F u) z)

private theorem diff_integral {b : ℝ → ℝ} {a : ℂ}
    (meas : ∀ z, Measurable (fun u => F u z))
    (dif : ∀ᵐ u ∂μ, Differentiable ℂ (F u))
    (ib : Integrable b μ)
    (bd : ∀ᵐ u ∂μ, ∀ z ∈ closedBall a 2, ‖F u z‖ ≤ b u) :
    DiffContOnCl ℂ (fun z => ∫ u, F u z ∂μ) (ball a 1) := by
  have norm_le (z : ℂ) (hz : z ∈ closedBall a 1) :
      ∀ᵐ u ∂μ, ‖F u z‖ ≤ b u := by
    filter_upwards [bd] with u hu
    exact hu z (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hz)
  have dnorm_le : ∀ᵐ u ∂μ, ∀ z ∈ ball a 1, ‖deriv (F u) z‖ ≤ b u := by
    filter_upwards [dif,bd] with u hu hb
    intro z hz
    have h (w : ℂ) (hw : w ∈ sphere z 1) : ‖F u w‖ ≤ b u := by
      apply hb
      rw [mem_closedBall]
      linarith [dist_triangle w z a,mem_sphere.mp hw,mem_ball.mp hz]
    simpa only [div_one] using
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hu.diffContOnCl h
  constructor
  · intro z hz
    have der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => F u w) (F' := fun w u => deriv (F u) w)
      (isOpen_ball.mem_nhds hz)
      (Eventually.of_forall fun w => (meas w).aestronglyMeasurable)
      (ib.mono' (meas z).aestronglyMeasurable (norm_le z (ball_subset_closedBall hz)))
      (deriv_measurable meas dif z) dnorm_le ib
      (dif.mono fun u hu w _ => (hu w).hasDerivAt)
    exact der.2.differentiableAt.differentiableWithinAt
  · exact continuousOn_of_dominated (F := fun w u => F u w)
      (fun z _ => (meas z).aestronglyMeasurable)
      (fun z hz => norm_le z (closure_ball_subset_closedBall hz))
      ib (dif.mono fun _ hu => hu.continuous.continuousOn)

theorem extension {D : ℝ → ℝ → ℝ} (h : HolomorphicData D) :
    GaussianExtension (perturb D) := by
  obtain ⟨F,M,c,hc,im,meas,dif,ev⟩ := h
  let G (z : ℂ) := ((1/√π:ℝ):ℂ) * ∫ u in Ioi (1:ℝ), F u z
  let A := (1/√π) * ∫ u in Ioi (1:ℝ), M u
  refine ⟨G,|A|+1,c,by positivity,hc,?_⟩
  filter_upwards [ev] with r hr
  have ae : ∀ᵐ u ∂volume.restrict (Ioi (1:ℝ)), 1 < u :=
    ae_restrict_mem measurableSet_Ioi
  have ib := (show Integrable M (volume.restrict (Ioi (1:ℝ))) from im).mul_const
    (exp (-(c*r^2)))
  have bd := ae.mono fun u hu => (hr u hu).2
  have ir : IntegrableOn (fun u => F u r) (Ioi (1:ℝ)) := by
    exact ib.mono' (meas r).aestronglyMeasurable
      (bd.mono fun _ hb => hb r (mem_closedBall_self (by norm_num)))
  refine ⟨?_,?_,?_⟩
  · unfold G
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,perturb]
    congr 1
    exact (integral_re ir).symm.trans
      (integral_congr_ae (ae.mono fun u hu => (hr u hu).1))
  · exact (diff_integral meas (ae.mono dif) ib bd).const_smul ((1/√π:ℝ):ℂ)
  · intro z hz
    have hz2 : z ∈ closedBall (r:ℂ) 2 := by
      rw [mem_closedBall,mem_sphere.mp hz]; norm_num
    have bnd := norm_integral_le_of_norm_le (f := fun u => F u z) ib
      (bd.mono fun _ hb => hb z hz2)
    rw [integral_mul_const] at bnd
    unfold G
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/√π)]
    apply (mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ 1/√π)).trans
    rw [← mul_assoc,neg_mul]
    exact mul_le_mul_of_nonneg_right ((le_abs_self A).trans (by linarith)) (exp_pos _).le

end HolomorphicData
end Thomson.Email
