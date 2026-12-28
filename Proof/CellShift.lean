module

public import CellKernel

@[expose] public section

/-!
# Relative shifts of a positive planar quadratic form
The error of a shift and the reverse shift have a common quadratic part.
These bounds allow the cancellation to take place before any summation.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real

theorem quad_neg (g : Strain) (x : Vec) : quad g (-x) = quad g x := by
  simp only [quad,Prod.fst_neg,Prod.snd_neg]
  ring

theorem quad_add_sub (g : Strain) (v y : Vec) :
    quad g (v+y) + quad g (v-y) = 2 * quad g v + 2 * quad g y := by
  simp only [quad,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

theorem quad_cross (g : Strain) (v y : Vec) :
    (quad g (v+y) - quad g v - quad g y)^2 =
      4*quad g v*quad g y - 4*g.det*(v.1*y.2-v.2*y.1)^2 := by
  simp only [quad,Prod.fst_add,Prod.snd_add,Strain.det]
  ring

variable {g : Strain} {v y : Vec}

theorem quad_delta_sq (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    (h : quad g y ≤ quad g v) :
    (quad g (v+y) - quad g v)^2 ≤ 10*quad g v*quad g y := by
  have nn : 0 ≤ quad g y :=
    (div_nonneg (quad_zero_nonneg y) (by norm_num : (0:ℝ) ≤ 2)).trans (quad_bounds hg y).1
  have eq := quad_cross g v y
  rw [hd] at eq
  linarith only [eq, sq_nonneg (v.1*y.2-v.2*y.1),
    sq_nonneg (quad g (v+y) - quad g v - 2*quad g y), mul_le_mul_of_nonneg_right h nn]

def shiftRatio (g : Strain) (v y : Vec) := (quad g (v+y) - quad g v) / quad g v


theorem shift_ratio (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    (hv : 0 < quad g v) (h : 64*quad g y ≤ quad g v) :
    (shiftRatio g v y)^2 ≤ 10*(quad g y/quad g v) ∧ |shiftRatio g v y| ≤ 1/2 := by
  have le : (shiftRatio g v y)^2 ≤ 10*(quad g y/quad g v) := by
    rw [shiftRatio,div_pow,div_le_iff₀ (by positivity)]
    convert quad_delta_sq hg hd (show quad g y ≤ quad g v by linarith only [h,hv]) using 1
    field_simp
  refine ⟨le,?_⟩
  have hq : quad g y / quad g v ≤ 1/64 := (div_le_iff₀ hv).mpr (by linarith only [h])
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    (by rw [sq_abs]; linarith only [le,hq])

theorem shift_sum (g : Strain) (v y : Vec) :
    shiftRatio g v y + shiftRatio g v (-y) = 2*(quad g y/quad g v) := by
  rw [shiftRatio,shiftRatio,← sub_eq_add_neg,← add_div,← mul_div_assoc]
  congr 1
  linarith only [quad_add_sub g v y]

theorem shifted_exp {v : Vec} (hv : 0 < quad g v) (y : Vec) (t : ℝ) :
    gauss g t (v+y) = exp (-(π*t*quad g v) + (-(π*t*quad g v))*shiftRatio g v y) := by
  rw [gauss,shiftRatio]
  congr 1
  field_simp
  ring

end Thomson.Competitor.Planar

