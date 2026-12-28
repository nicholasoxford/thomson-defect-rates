module

public import HankelPlane

@[expose] public section

/-!
# Mehler–Dirichlet formula with a regular integration variable

For `z = sin (θ/2)` with `0 ≤ θ < π`, substituting
`sin (φ/2) = z sin t` in the classical formula removes its endpoint
singularity. We prove the regular formula directly, by integrating a
total derivative to establish the Legendre recurrence.
-/
noncomputable section
namespace Thomson.Email
open Real Legendre

def mehlerFn (j : ℕ) (z t : ℝ) :=
  cos ((2*(j:ℝ)+1)*arcsin (z*sin t)) / cos (arcsin (z*sin t))

variable {z : ℝ}

private theorem mehler_range (hz : 0 ≤ z) (small : z < 1) (t : ℝ) :
    -1 < z*sin t ∧ z*sin t < 1 := by
  apply abs_lt.mp
  rw [abs_mul,abs_of_nonneg hz]
  exact (mul_le_of_le_one_right hz (abs_sin_le_one t)).trans_lt small

theorem mehler_den_pos (hz : 0 ≤ z) (small : z < 1) (t : ℝ) :
    0 < cos (arcsin (z*sin t)) := by
  obtain ⟨lo,hi⟩ := mehler_range hz small t
  rw [cos_arcsin,Real.sqrt_pos]
  nlinarith

theorem mehler_cont (j : ℕ) (hz : 0 ≤ z) (small : z < 1) :
    Continuous (mehlerFn j z) := by
  unfold mehlerFn
  exact Continuous.div (by fun_prop) (by fun_prop) fun t => (mehler_den_pos hz small t).ne'

private theorem mehler_angles (j : ℕ) (a : ℝ) :
    cos ((2*(((j+1:ℕ):ℝ))+1)*a) = cos ((2*(j:ℝ)+1)*a + 2*a) ∧
    cos ((2*(((j-1:ℕ):ℝ))+1)*a) = cos ((2*(j:ℝ)+1)*a - 2*a) := by
  constructor
  · rw [Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  · cases j with
    | zero =>
      norm_num
      rw [show a - 2*a = -a by ring, cos_neg]
    | succ j =>
      rw [Nat.succ_sub_one,Nat.cast_succ]
      congr 1
      ring

private theorem mehler_identity (j : ℕ) (a t : ℝ) (sa : sin a = z*sin t)
    (ca : 0 < cos a) :
    (2*z*(-sin t))*sin ((2*(j:ℝ)+1)*a) +
      (2*z*cos t)*(cos ((2*(j:ℝ)+1)*a)*((2*(j:ℝ)+1)*((cos a)⁻¹*(z*cos t)))) =
      ((j:ℝ)+1)*(cos ((2*(((j+1:ℕ):ℝ))+1)*a) / cos a) +
      (j:ℝ)*(cos ((2*(((j-1:ℕ):ℝ))+1)*a) / cos a) -
      (2*(j:ℝ)+1)*(1-2*z^2)*(cos ((2*(j:ℝ)+1)*a) / cos a) := by
  rw [(mehler_angles j a).1,(mehler_angles j a).2,cos_add,cos_sub,
    cos_two_mul_eq_one_sub,sin_two_mul,sa]
  field_simp
  linear_combination 2*z^2*(2*(j:ℝ)+1)*cos ((2*(j:ℝ)+1)*a) * sin_sq_add_cos_sq t

private theorem mehler_deriv (j : ℕ) (hz : 0 ≤ z) (small : z < 1) (t : ℝ) :
    HasDerivAt (fun x => 2*z*cos x*sin ((2*(j:ℝ)+1)*arcsin (z*sin x)))
      (((j:ℝ)+1)*mehlerFn (j+1) z t + (j:ℝ)*mehlerFn (j-1) z t -
        (2*(j:ℝ)+1)*(1-2*z^2)*mehlerFn j z t) t := by
  obtain ⟨lo,hi⟩ := mehler_range hz small t
  have ca := mehler_den_pos hz small t
  have d : HasDerivAt arcsin (cos (arcsin (z*sin t)))⁻¹ (z*sin t) :=
    sinPartialHomeomorph.hasDerivAt_symm ⟨lo,hi⟩ ca.ne' (hasDerivAt_sin _)
  have h := d.comp t ((hasDerivAt_sin t).const_mul z)
  apply (((hasDerivAt_cos t).const_mul (2*z)).mul
    (h.const_mul (2*(j:ℝ)+1)).sin).congr_deriv
  exact mehler_identity j _ t (sin_arcsin lo.le hi.le) ca

private theorem mehler_three (j : ℕ) (hz : 0 ≤ z) (small : z < 1) :
    ((j:ℝ)+1)*(∫ t in (0:ℝ)..(π/2), mehlerFn (j+1) z t) +
      (j:ℝ)*(∫ t in (0:ℝ)..(π/2), mehlerFn (j-1) z t) -
      (2*(j:ℝ)+1)*(1-2*z^2)*(∫ t in (0:ℝ)..(π/2), mehlerFn j z t) = 0 := by
  have c1 := (mehler_cont (j+1) hz small).const_mul ((j:ℝ)+1)
  have c2 := (mehler_cont (j-1) hz small).const_mul (j:ℝ)
  have c3 := (mehler_cont j hz small).const_mul ((2*(j:ℝ)+1)*(1-2*z^2))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π/2)
    (fun t _ => mehler_deriv j hz small t) (((c1.add c2).sub c3).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
      (f := fun x => ((j:ℝ)+1)*mehlerFn (j+1) z x + (j:ℝ)*mehlerFn (j-1) z x)
      ((c1.add c2).intervalIntegrable _ _)
      (c3.intervalIntegrable _ _),
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  simpa only [cos_pi_div_two,mul_zero,zero_mul,sin_zero,arcsin_zero,sub_zero] using e

theorem mehler (j : ℕ) {z : ℝ} (hz : 0 ≤ z) (small : z < 1) :
    (∫ t in (0:ℝ)..(π/2), mehlerFn j z t) = π/2 * L j (1-2*z^2) := by
  have base : (∫ t in (0:ℝ)..(π/2), mehlerFn 0 z t) = π/2 := by
    have one (t : ℝ) : mehlerFn 0 z t = 1 := by
      simp [mehlerFn,div_self (mehler_den_pos hz small t).ne']
    simp [one,intervalIntegral.integral_const]
  induction j using Nat.twoStepInduction with
  | zero => simpa [L] using base
  | one =>
    have e := mehler_three 0 hz small
    simp only [base,Nat.cast_zero,zero_add,one_mul,zero_mul,mul_zero,add_zero] at e
    rw [L]
    linarith only [e]
  | more j h k =>
    have e := mehler_three (j+1) hz small
    rw [Nat.add_sub_cancel,h,k,Nat.cast_add,Nat.cast_one] at e
    rw [L]
    field_simp
    linarith only [e]

end Thomson.Email
