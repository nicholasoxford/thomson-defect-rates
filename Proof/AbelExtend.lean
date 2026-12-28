module

public import AbelCurve

@[expose] public section

/-!
# Positive extension of the arc slope by its tangent

A cutoff below the first singularity gives a globally differentiable
slope whose derivative agrees from both sides at the join.
-/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory Filter Topology

def extendedSlope (h b t : ℝ) :=
  if t ≤ b then arcSlope h t else arcSlope h b + arcCurve h b * (t-b)

def extendedCurve (h b t : ℝ) := arcCurve h (min t b)

variable {h b t : ℝ}

theorem extendedSlope_eq (h : ℝ) (le : t ≤ b) : extendedSlope h b t = arcSlope h t :=
  ite_eq_left le

theorem extendedSlope_right (h : ℝ) (le : b ≤ t) :
    extendedSlope h b t = arcSlope h b + arcCurve h b * (t-b) := by
  rcases le.eq_or_lt with rfl|lt
  · simp [extendedSlope]
  · exact ite_eq_right lt.not_ge

theorem extendedCurve_eq (h : ℝ) (le : t ≤ b) : extendedCurve h b t = arcCurve h t := by
  rw [extendedCurve,min_eq_left le]

private theorem below (small : h^2*b < 4) (le : t ≤ b) : h^2*t < 4 :=
  (mul_le_mul_of_nonneg_left le (sq_nonneg h)).trans_lt small

theorem arcSlope_pos (small : h^2*t < 4) : 0 < arcSlope h t := by
  have pos (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : 0 < √(1-h^2*t*z^2/4) := by
    apply sqrt_pos.mpr
    have le : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
    rcases le_or_gt 0 (h^2*t) with hp|hn
    · linarith only [small,mul_le_of_le_one_right hp le]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg z)]
  unfold arcSlope
  refine div_pos (intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_) (sqrt_pos.mpr (by linarith))
  · exact ContinuousOn.inv₀ (f := fun z : ℝ => √(1-h^2*t*z^2/4)) (by fun_prop)
      fun z hz => (pos z hz).ne'
  · exact fun z hz => (inv_pos.mpr (pos z ⟨hz.1.le,hz.2⟩)).le
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,inv_pos.mpr (pos 0 (left_mem_Icc.mpr zero_le_one))⟩

theorem extendedSlope_deriv (small : h^2*b < 4) (t : ℝ) :
    HasDerivAt (extendedSlope h b) (extendedCurve h b t) t := by
  have left (le : t ≤ b) :
      HasDerivWithinAt (extendedSlope h b) (extendedCurve h b t) (Iic b) t := by
    rw [extendedCurve_eq h le]
    exact (arcSlope_deriv (below small le)).hasDerivWithinAt.congr
      (fun _ hx => extendedSlope_eq h hx) (extendedSlope_eq h le)
  have right (le : b ≤ t) :
      HasDerivWithinAt (extendedSlope h b) (extendedCurve h b t) (Ici b) t := by
    rw [extendedCurve,min_eq_right le]
    have der := (((hasDerivAt_id' t).sub_const b).const_mul (arcCurve h b)).const_add
      (arcSlope h b)
    rw [mul_one] at der
    exact der.hasDerivWithinAt.congr
      (fun _ hx => extendedSlope_right h hx) (extendedSlope_right h le)
  rcases lt_trichotomy t b with lt|rfl|gt
  · exact (left lt.le).hasDerivAt (Iic_mem_nhds lt)
  · exact ((left le_rfl).union (right le_rfl)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (right gt.le).hasDerivAt (Ici_mem_nhds gt)

theorem extendedSlope_cont (small : h^2*b < 4) : Continuous (extendedSlope h b) :=
  continuous_iff_continuousAt.mpr fun t => (extendedSlope_deriv small t).continuousAt

theorem extendedCurve_cont (small : h^2*b < 4) : Continuous (extendedCurve h b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (arcCurve_cont (below small (min_le_right t b))).comp (f := fun u => min u b)
    (continuous_id'.min continuous_const).continuousAt

theorem extendedCurve_nonneg (h b t : ℝ) : 0 ≤ extendedCurve h b t :=
  arcCurve_nonneg h (min t b)

theorem extendedSlope_pos (small : h^2*b < 4) (t : ℝ) : 0 < extendedSlope h b t := by
  rcases le_total t b with le|le
  · rw [extendedSlope_eq h le]
    exact arcSlope_pos (below small le)
  · rw [extendedSlope_right h le]
    exact add_pos_of_pos_of_nonneg (arcSlope_pos small)
      (mul_nonneg (arcCurve_nonneg h b) (sub_nonneg.mpr le))

theorem extendedSlope_mono (small : h^2*b < 4) : Monotone (extendedSlope h b) :=
  monotone_of_hasDerivAt_nonneg (extendedSlope_deriv small) (extendedCurve_nonneg h b)

theorem extendedSlope_one_le (small : h^2*b < 4) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    1 ≤ extendedSlope h b t := by
  have e := extendedSlope_mono small ht
  rwa [extendedSlope_eq h hb,arcSlope_zero] at e

end Thomson.Email
