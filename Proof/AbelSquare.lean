module

public import MehlerChange

@[expose] public section

/-!
# Squared arc coordinates

An average of the derivative of arcsine represents the ratio
`arcsin x / x` without division by x. This gives a regular expression
for the derivative of the squared arc, with value one at the origin.
-/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory

def arcSquared (h t : ℝ) := (psi h (√t))^2

def arcSlope (h t : ℝ) :=
  (∫ z in (0:ℝ)..1, (√(1-h^2*t*z^2/4))⁻¹) / √(1-h^2*t/4)

private theorem inverse_sine {x : ℝ} (hx : 0 ≤ x) (s : x < 1) :
    HasDerivAt arcsin (√(1-x^2))⁻¹ x := by
  have ca : 0 < cos (arcsin x) := by
    rw [cos_arcsin,sqrt_pos]
    nlinarith
  rw [← cos_arcsin]
  exact sinPartialHomeomorph.hasDerivAt_symm
    ⟨(by norm_num : (-1:ℝ) < 0).trans_le hx,s⟩ ca.ne' (hasDerivAt_sin _)

private theorem inverse_sine_int {x : ℝ} (hx : 0 < x) (s : x < 1) :
    (∫ z in (0:ℝ)..1, (√(1-(x*z)^2))⁻¹) = x⁻¹ * arcsin x := by
  let f (u : ℝ) := (√(1-u^2))⁻¹
  have c : ContinuousOn f (Icc 0 x) := by
    refine ContinuousOn.inv₀ (f := fun u : ℝ => √(1-u^2)) (by fun_prop) ?_
    intro u hu
    have nn := hu.1
    have lt := hu.2.trans_lt s
    exact (sqrt_pos.mpr (show 0 < 1-u^2 by nlinarith)).ne'
  have d (u : ℝ) (hu : u ∈ uIcc 0 x) : HasDerivAt arcsin (f u) u := by
    rw [uIcc_of_le hx.le] at hu
    exact inverse_sine hu.1 (hu.2.trans_lt s)
  change (∫ z in (0:ℝ)..1, f (x*z)) = _
  rw [intervalIntegral.integral_comp_mul_left f hx.ne',mul_zero,mul_one,smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable_of_Icc hx.le),
    arcsin_zero,sub_zero]

private theorem square_range {h t : ℝ} (small : h^2*t < 4) (ht : 0 ≤ t) :
    h*√t/2 < 1 := by
  have eq : (h*√t/2)^2 = h^2*t/4 := by
    rw [div_pow,mul_pow,sq_sqrt ht]
    ring
  nlinarith

theorem arcSlope_eq {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (small : h^2*t < 4) :
    arcSlope h t = psi h (√t) / √t / √(1-h^2*t/4) := by
  have eq (z : ℝ) : h^2*t*z^2/4 = (h*√t/2*z)^2 := by
    rw [mul_pow,div_pow,mul_pow,sq_sqrt ht.le]
    ring
  unfold arcSlope
  simp_rw [eq]
  rw [inverse_sine_int (by positivity) (square_range small ht.le),psi]
  field_simp

theorem arcSquared_deriv {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (small : h^2*t < 4) :
    HasDerivAt (arcSquared h) (arcSlope h t) t := by
  have d := ((Real.hasDerivAt_sqrt ht.ne').const_mul h).div_const 2
  have inv := inverse_sine (by positivity) (square_range small ht.le)
  have e := (((inv.comp t d).const_mul 2).div_const h).pow 2
  apply e.congr_deriv
  rw [arcSlope_eq hh ht small,psi]
  simp only [Function.comp_apply,Nat.cast_ofNat, Nat.reduceSub,pow_one]
  rw [show (h*√t/2)^2 = h^2*t/4 by rw [div_pow,mul_pow,sq_sqrt ht.le]; ring]
  have pos : 0 < √(1-h^2*t/4) := sqrt_pos.mpr (by linarith)
  field_simp

theorem arcSlope_zero (h : ℝ) : arcSlope h 0 = 1 := by
  simp [arcSlope,intervalIntegral.integral_const]

end Thomson.Email
