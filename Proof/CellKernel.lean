module

public import CompetitorHex
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
# Heat representation for the planar Coulomb kernel

The Frobenius norm controls the perturbation of squared distances. The
heat representation uses the Fourier convention with a factor of π, so
the Mellin integral gives the inverse distance with no extra coefficient.
-/

noncomputable section
namespace Thomson.Competitor.Planar

open Real MeasureTheory Set

def quad (g : Strain) (x : Vec) : ℝ :=
  (1+g.a)*x.1^2 + 2*g.b*x.1*x.2 + (1+g.c)*x.2^2

def gauss (g : Strain) (t : ℝ) (x : Vec) : ℝ :=
  exp (-π*t*quad g x)

theorem quad_zero (x : Vec) : quad Strain.zero x = x.1^2 + x.2^2 := by
  simp [quad, Strain.zero]

theorem quad_zero_nonneg (x : Vec) : 0 ≤ quad Strain.zero x := by
  rw [quad_zero]
  positivity

theorem quad_zero_pos {x : Vec} (hx : x ≠ 0) : 0 < quad Strain.zero x := by
  rw [quad_zero]
  by_cases h : x.1 = 0
  · have hy : x.2 ≠ 0 := fun he => hx (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

/-- Frobenius Cauchy–Schwarz with the matrix of rank one formed from x. -/
theorem quad_diff_sq (g : Strain) (x : Vec) :
    (quad g x - quad Strain.zero x)^2 ≤ g.norm2 * (quad Strain.zero x)^2 := by
  rw [quad_zero]
  unfold quad Strain.norm2
  linarith only [sq_nonneg (g.a*x.1*x.2 - g.b*x.1^2),
    sq_nonneg (g.a*x.2^2 - g.c*x.1^2), sq_nonneg (g.b*x.2^2 - g.c*x.1*x.2)]

theorem quad_diff_le (g : Strain) (x : Vec) :
    |quad g x - quad Strain.zero x| ≤ √g.norm2 * quad Strain.zero x := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (quad_zero_nonneg _))).mp
  rw [sq_abs, mul_pow, sq_sqrt g.norm2_nonneg]
  exact quad_diff_sq g x

theorem quad_bounds {g : Strain} (hg : g.norm2 ≤ 1/16) (x : Vec) :
    quad Strain.zero x / 2 ≤ quad g x ∧ quad g x ≤ 2 * quad Strain.zero x := by
  have small : √g.norm2 ≤ 1/4 := (sqrt_le_left (by norm_num)).mpr (by linarith)
  have nn := quad_zero_nonneg x
  have err := abs_le.mp ((quad_diff_le g x).trans (mul_le_mul_of_nonneg_right small nn))
  constructor <;> linarith only [nn, err.1, err.2]

theorem quad_pos {g : Strain} (hg : g.norm2 ≤ 1/16) {x : Vec} (hx : x ≠ 0) :
    0 < quad g x :=
  (half_pos (quad_zero_pos hx)).trans_le (quad_bounds hg x).1

theorem gauss_integral {g : Strain} (hg : g.norm2 ≤ 1/16) {x : Vec} (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), gauss g t x / √t) = kernel g x := by
  have hq := quad_pos hg hx
  have hp := mul_pos pi_pos hq
  calc
    _ = ∫ t in Ioi (0 : ℝ), t ^ ((1:ℝ)/2 - 1) * exp (-(π * quad g x * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [gauss, show (1:ℝ)/2 - 1 = -(1/2) by norm_num,
        Real.rpow_neg (le_of_lt ht), ← Real.sqrt_eq_rpow,
        show -π*t*quad g x = -(π * quad g x * t) by ring]
      rw [div_eq_mul_inv, mul_comm]
    _ = (√(quad g x))⁻¹ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : 0 < (1:ℝ)/2) hp,
        Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv,
        Real.sqrt_mul pi_pos.le]
      have hπ : 0 < √π := by positivity
      field_simp
    _ = _ := rfl

theorem gauss_integrable {g : Strain} (hg : g.norm2 ≤ 1/16) {x : Vec} (hx : x ≠ 0) :
    IntegrableOn (fun t => gauss g t x / √t) (Ioi (0 : ℝ)) := by
  by_contra bad
  have hp : 0 < kernel g x := inv_pos.mpr (sqrt_pos.mpr (quad_pos hg hx))
  exact hp.ne' ((gauss_integral hg hx).symm.trans (integral_undef bad))

end Thomson.Competitor.Planar
