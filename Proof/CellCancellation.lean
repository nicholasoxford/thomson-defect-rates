module

public import CellShift
public import CellGaussianTaylor

@[expose] public section

/-!
# A summable majorant after reversing the shift
The sum of opposite displacements cancels the linear term of the
exponential. The remaining Gaussian is evaluated at a quarter of the time.
-/

noncomputable section
namespace Thomson.Competitor.Planar
open Real Set MeasureTheory

private theorem shift_error {u a r : ℝ}
    (hu : 0 ≤ u) (ha : a^2 ≤ 10*r) (he : |a| ≤ 1/2) :
    |exp (-u + -u*a) - (1 + -u*a)*exp (-u)| ≤ 640*r*exp (-u/4) := by
  have hr : 0 ≤ r := by linarith only [ha,sq_nonneg a]
  have b : |-u * a| ≤ u/2 := by
    rw [abs_mul,abs_neg, abs_of_nonneg hu]
    linarith only [mul_le_mul_of_nonneg_left he hu]
  refine (exp_taylor hu b).trans ?_
  rw [mul_pow,neg_sq]
  have m := mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg u) (exp_pos (-u/2)).le)
  have n := mul_le_mul_of_nonneg_left (absorb_sq hu) hr
  linarith only [m,n]

private theorem opposite {u a b r : ℝ} (hu : 0 ≤ u)
    (ha : a^2 ≤ 10*r ∧ |a| ≤ 1/2) (hb : b^2 ≤ 10*r ∧ |b| ≤ 1/2)
    (sum : a + b = 2*r) :
    |exp (-u + -u*a) + exp (-u + -u*b) - 2*exp (-u)| ≤ 1284*r*exp (-u/4) := by
  have hr : 0 ≤ r := by linarith only [ha.1,sq_nonneg a]
  have le : u*exp (-u) ≤ 2*exp (-u/4) := by
    have b := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u/2)) (exp_pos (-u)).le
    rw [← exp_add] at b
    linarith only [b, exp_le_exp.mpr (show u/2 + -u ≤ -u/4 by linarith),exp_pos (-u)]
  have nn : 0 ≤ u * r * exp (-u) := by positivity
  have first := abs_le.mp (shift_error hu ha.1 ha.2)
  have second := abs_le.mp (shift_error hu hb.1 hb.2)
  have s := congrArg (fun x => u*x*exp (-u)) sum
  have d := mul_le_mul_of_nonneg_left le hr
  exact abs_le.mpr ⟨by linarith only [first.1,second.1,s,d],
    by linarith only [first.2,second.2,s,nn,mul_nonneg hr (exp_pos (-u/4)).le]⟩


theorem gauss_second {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    {v y : Vec} (hv : 0 < quad g v) (h : 64*quad g y ≤ quad g v)
    {t : ℝ} (ht : 0 ≤ t) :
    |gauss g t (v+y) + gauss g t (v-y) - 2*gauss g t v| ≤
      1284 * (quad g y / quad g v) * gauss g (t/4) v := by
  have neg : 64*quad g (-y) ≤ quad g v := by rwa [quad_neg]
  have b := shift_ratio hg hd hv neg
  rw [quad_neg] at b
  have z := opposite (mul_nonneg (mul_nonneg pi_pos.le ht) hv.le)
    (shift_ratio hg hd hv h) b (shift_sum g v y)
  rw [sub_eq_add_neg v y, shifted_exp hv y, shifted_exp hv (-y)]
  rw [show gauss g t v = exp (-(π*t*quad g v)) by unfold gauss; ring_nf,
    show gauss g (t/4) v = exp (-(π*t*quad g v)/4) by unfold gauss; ring_nf]
  exact z

end Thomson.Competitor.Planar

