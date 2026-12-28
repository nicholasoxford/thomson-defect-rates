module

public import RadialJet

@[expose] public section

/-! # A finite-interval bound with explicit boundary terms
Both intervals adjacent to a join will use the same theorem. No
fourth derivative across a join is required. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set Filter Topology

theorem fourth_integral {a b K : ℝ} (ha : 0 < a) (ab : a ≤ b) (hk : 0 ≤ K) :
    (∫ r in a..b, K/r^4) ≤ K/a^3 := by
  have pos (r : ℝ) (hr : r ∈ uIcc a b) : 0 < r := by
    rw [uIcc_of_le ab] at hr
    exact ha.trans_le hr.1
  have cont : ContinuousOn (fun r : ℝ => K/r^4) (uIcc a b) :=
    continuousOn_const.div ((continuous_id'.pow 4).continuousOn) (fun r hr => (pow_ne_zero _ (pos r hr).ne'))
  have der (r : ℝ) (hr : r ∈ uIcc a b) :
      HasDerivAt (fun t => (-K/3)/t^3) (K/r^4) r := by
    have hp := pos r hr
    apply ((hasDerivAt_const r (-K/3)).div ((hasDerivAt_id' r).pow 3)
      (by exact pow_ne_zero _ hp.ne')).congr_deriv
    norm_num
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable]
  have hb := ha.trans_le ab
  linarith only [show 0 ≤ K/a^3 by positivity,show 0 ≤ K/b^3 by positivity,
    show (-K/3)/b^3 = -(K/b^3)/3 by ring,show (-K/3)/a^3 = -(K/a^3)/3 by ring]

theorem segment_error {F E G : ℝ → ℝ} {a b K w : ℝ}
    (ha : 0 < a) (ab : a ≤ b) (hk : 0 ≤ K)
    (cf : ContinuousOn F (Icc a b)) (ce : ContinuousOn E (Icc a b))
    (bound : ∀ r ∈ Icc a b, |E r| ≤ K/r^4)
    (diff : ∀ r ∈ Icc a b, HasDerivAt G (w * F r - E r) r) :
    |w * (∫ r in a..b, F r) - (G b - G a)| ≤ K/a^3 := by
  have d (r : ℝ) (hr : r ∈ uIcc a b) : HasDerivAt G (w * F r - E r) r :=
    diff r (by rwa [uIcc_of_le ab] at hr)
  have ci : ContinuousOn (fun r => w * F r - E r) (Icc a b) :=
    (continuousOn_const.mul cf).sub ce
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt d (ci.intervalIntegrable_of_Icc ab)
  rw [intervalIntegral.integral_sub (f := fun r => w*F r) ((show ContinuousOn (fun r => w*F r) (Icc a b) from continuousOn_const.mul cf).intervalIntegrable_of_Icc ab)
     (ce.intervalIntegrable_of_Icc ab),intervalIntegral.integral_const_mul] at eq
  have cu : ContinuousOn (fun r : ℝ => K/r^4) (Icc a b) :=
    continuousOn_const.div ((continuous_id'.pow 4).continuousOn)
      (fun _ hr => pow_ne_zero _ (ha.trans_le hr.1).ne')
  rw [← eq,sub_sub_cancel]
  exact (intervalIntegral.abs_integral_le_integral_abs ab).trans
    ((intervalIntegral.integral_mono_on ab (ce.abs.intervalIntegrable_of_Icc ab)
      (cu.intervalIntegrable_of_Icc ab) bound).trans (fourth_integral ha ab hk))

end Thomson.Email
