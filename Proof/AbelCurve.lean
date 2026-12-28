module

public import AbelSquare
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Differentiation of the regularized arc slope

The radicand is positive on the entire unit interval for every parameter
with `h^2*t < 4`. The argument therefore extends to negative parameters and
through zero. A single compact rectangle provides the local domination
needed to differentiate and to establish continuity of the derivative.
-/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory Filter Topology

private def A (h t z : ℝ) := (√(1-h^2*t*z^2/4))⁻¹
private def B (h t z : ℝ) := (h^2*z^2/8)*(A h t z)^3

def arcCurve (h t : ℝ) :=
  (∫ z in (0:ℝ)..1, B h t z) * A h t 1 + (∫ z in (0:ℝ)..1, A h t z) * B h t 1

variable {h t z : ℝ}

private theorem rad_pos (small : h^2*t < 4) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < 1-h^2*t*z^2/4 := by
  have zle : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
  rcases le_or_gt 0 (h^2*t) with pos|neg
  · linarith only [small,mul_le_of_le_one_right pos zle]
  · linarith only [mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg z)]

private theorem A_deriv (small : h^2*t < 4) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => A h r z) (B h t z) t := by
  have r := rad_pos small hz
  have d := (((((hasDerivAt_id' t).const_mul (h^2)).mul_const (z^2)).div_const 4).const_sub 1)
  apply ((d.sqrt r.ne').inv (sqrt_pos.mpr r).ne').congr_deriv
  unfold B A
  ring

private theorem A_int (small : h^2*t < 4) :
    IntervalIntegrable (A h t) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact ContinuousOn.inv₀ (f := fun z : ℝ => √(1-h^2*t*z^2/4)) (by fun_prop)
    fun _ hz => (sqrt_pos.mpr (rad_pos small hz)).ne'

private theorem B_cont (small : h^2*t < 4) (hz : z ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun r => B h r z) t := by
  exact continuousAt_const.mul ((A_deriv small hz).continuousAt.pow 3)

private theorem A_int_deriv (small : h^2*t < 4) :
    HasDerivAt (fun r => ∫ z in (0:ℝ)..1, A h r z) (∫ z in (0:ℝ)..1, B h t z) t ∧
    ContinuousAt (fun r => ∫ z in (0:ℝ)..1, B h r z) t := by
  have nb : {r : ℝ | h^2*r < 4} ∈ 𝓝 t :=
    (isOpen_lt (by fun_prop : Continuous (fun r : ℝ => h^2*r)) continuous_const).mem_nhds small
  obtain ⟨a,b,_,box,sub⟩ := exists_Icc_mem_subset_of_mem_nhds nb
  have cc : ContinuousOn (Function.uncurry (A h)) (Icc a b ×ˢ Icc (0:ℝ) 1) := by
    exact ContinuousOn.inv₀ (f := fun p : ℝ × ℝ => √(1-h^2*p.1*p.2^2/4)) (by fun_prop)
      fun _ hp => (sqrt_pos.mpr (rad_pos (sub hp.1) hp.2)).ne'
  have cd : ContinuousOn (Function.uncurry (B h)) (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    ContinuousOn.mul (f := fun p : ℝ × ℝ => h^2*p.2^2/8) (by fun_prop) (cc.pow 3)
  obtain ⟨M,bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cd
  have unit {u : ℝ} (hu : u ∈ uIoc (0:ℝ) 1) : u ∈ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at hu
    exact ⟨hu.1.le,hu.2⟩
  have ma (r : ℝ) : Measurable (A h r) := by unfold A; fun_prop
  have mb (r : ℝ) : Measurable (B h r) := by unfold B A; fun_prop
  constructor
  · refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := A h) (F' := B h) (bound := fun _ => M) box
      (Eventually.of_forall fun r => (ma r).aestronglyMeasurable)
      (A_int small) (mb t).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
    · exact ae_of_all _ fun u hu r hr => bd (r,u) ⟨hr,unit hu⟩
    · exact ae_of_all _ fun _ hu _ hr => A_deriv (sub hr) (unit hu)
  · apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := B h) (f := B h t) (fun _ => M)
      (Eventually.of_forall fun r => (mb r).aestronglyMeasurable) _ intervalIntegrable_const
    · exact ae_of_all _ fun _ hu => B_cont small (unit hu)
    · filter_upwards [box] with r hr
      exact ae_of_all _ fun u hu => bd (r,u) ⟨hr,unit hu⟩

theorem arcSlope_deriv (small : h^2*t < 4) :
    HasDerivAt (arcSlope h) (arcCurve h t) t := by
  have e : arcSlope h = fun r => (∫ z in (0:ℝ)..1, A h r z) * A h r 1 := by
    ext r
    simp [arcSlope,A,div_eq_mul_inv]
  rw [e]
  exact (A_int_deriv small).1.mul (A_deriv small (right_mem_Icc.mpr zero_le_one))

theorem arcCurve_cont (small : h^2*t < 4) : ContinuousAt (arcCurve h) t := by
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨d,c⟩ := A_int_deriv small
  exact (c.mul (A_deriv small one).continuousAt).add (d.continuousAt.mul (B_cont small one))

theorem arcCurve_nonneg (h t : ℝ) : 0 ≤ arcCurve h t := by
  have pa (z : ℝ) : 0 ≤ A h t z := by unfold A; positivity
  have pb (z : ℝ) : 0 ≤ B h t z := by unfold B A; positivity
  exact add_nonneg
    (mul_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun z _ => pb z)) (pa 1))
    (mul_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun z _ => pa z)) (pb 1))

end Thomson.Email
