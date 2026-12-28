module

public import HankelPlane
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Changing from the planar Fourier convention to the radial profile
convention used in the spherical projection. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set

theorem hankel_rescale (D : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    hankel D s = a^2 * hankel (fun r => D (a*r)) (s*a) := by
  have changeVar := integral_comp_mul_left_Ioi' (fun r => Jzero (s*r) * (r*D r)) 0 ha
  rw [mul_zero,smul_eq_mul] at changeVar
  unfold hankel
  rw [← changeVar,sq,mul_assoc]
  apply congrArg (a * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [← mul_assoc s a r]
  ring

def fourierScale : ℝ := 2 * √π

theorem fourierScale_pos : 0 < fourierScale := by unfold fourierScale; positivity

theorem fourierScale_square : fourierScale^2 = 4 * π := by
  rw [fourierScale,mul_pow,Real.sq_sqrt pi_pos.le]
  ring

theorem hankel_normalize (D g : ℝ → ℝ)
    (repr : ∀ r : ℝ, D (fourierScale*r) = g r)
    (eigen : ∀ w : ℝ, 0 ≤ w → 2 * π * hankel g (2*π*w) = -g w)
    (s : ℝ) (hs : 0 ≤ s) : hankel D s = -2 * D (2*s) := by
  let w := 2*s/fourierScale
  have h : 0 < fourierScale := fourierScale_pos
  have hw : 0 ≤ w := by unfold w; positivity
  have ws : fourierScale*w = 2*s := mul_div_cancel₀ _ h.ne'
  have freq : 2*π*w = s*fourierScale := by
    apply (mul_right_cancel₀ h.ne')
    linear_combination (2*π) * ws - s * fourierScale_square
  have e := eigen w hw
  rw [freq,← repr w,ws] at e
  have eq : (fun r => D (fourierScale*r)) = g := funext repr
  rw [hankel_rescale D h,eq,fourierScale_square]
  linarith only [e]

end Thomson.Email

