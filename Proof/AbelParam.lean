module

public import AbelBetaMap
public import AbelSecant

@[expose] public section

/-! Parametric integrals with the fixed beta weight on the open unit interval. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

theorem beta_continuous {X : Type*} [MetricSpace X] [ProperSpace X] {F : X → ℝ → ℝ}
    (c : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ t in Ioo (0:ℝ) 1, betaKernel 0 1 t * F x t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have box := (isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨B,bd⟩ := box.exists_bound_of_continuousOn c.continuousOn
  have cf (y : X) : Continuous (F y) := c.comp (continuous_const.prodMk continuous_id')
  refine continuousAt_of_dominated (bound := fun t => ‖betaKernel 0 1 t‖ * B)
      (Eventually.of_forall fun y => (beta_mul_integrable zero_lt_one
        (cf y).continuousOn).aestronglyMeasurable)
      ?_ ((beta_integrable zero_lt_one).norm.mul_const B) ?_
  · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bd (y,t) ⟨hy,Ioo_subset_Icc_self ht⟩) (norm_nonneg _)
  · exact ae_of_all _ fun t =>
      (continuous_const.mul (c.comp (continuous_id'.prodMk (continuous_const (y := t))))).continuousAt


theorem beta_derivative {F D : ℝ → ℝ → ℝ}
    (c : Continuous (Function.uncurry F)) (cd : Continuous (Function.uncurry D))
    (der : ∀ x t, HasDerivAt (fun y => F y t) (D x t) x) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in Ioo (0:ℝ) 1, betaKernel 0 1 t * F y t)
      (∫ t in Ioo (0:ℝ) 1, betaKernel 0 1 t * D x t) x := by
  have box := (isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨B,bd⟩ := box.exists_bound_of_continuousOn cd.continuousOn
  have cf (y : ℝ) : Continuous (F y) := c.comp (continuous_const.prodMk continuous_id')
  have cv : Continuous (D x) := cd.comp (continuous_const.prodMk continuous_id')
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y t => betaKernel 0 1 t * F y t)
      (F' := fun y t => betaKernel 0 1 t * D y t)
      (bound := fun t => ‖betaKernel 0 1 t‖ * B)
      (Metric.closedBall_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y => (beta_mul_integrable zero_lt_one
        (cf y).continuousOn).aestronglyMeasurable)
      (beta_mul_integrable zero_lt_one (cf x).continuousOn)
      (beta_mul_integrable zero_lt_one cv.continuousOn).aestronglyMeasurable
      ?_ ((beta_integrable zero_lt_one).norm.mul_const B)
      (ae_of_all _ fun t y _ => (der y t).const_mul _)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (bd (y,t) ⟨hy,Ioo_subset_Icc_self ht⟩) (norm_nonneg _)

end Thomson.Email

