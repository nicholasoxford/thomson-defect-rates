module

public import HankelPlane

@[expose] public section

/-!
# The radialized compact correction in physical space

The angular average uses one full turn with unit mass. The product
vanishes outside the open square, so the average is zero on and beyond
the circle of radius √2.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

def qTent (x : ℝ) := (max 0 (1-|x|))^2

def Qspace (r : ℝ) :=
  ∫ t in (0:ℝ)..1, qTent (r*cos (2*π*t)) * qTent (r*sin (2*π*t))

@[fun_prop] theorem qTent_cont : Continuous qTent := by
  unfold qTent
  fun_prop

theorem qTent_range (x : ℝ) : 0 ≤ qTent x ∧ qTent x ≤ 1 := by
  have hi : max 0 (1-|x|) ≤ 1 := max_le zero_le_one (sub_le_self _ (abs_nonneg _))
  exact ⟨sq_nonneg _,pow_le_one₀ (le_max_left _ _) hi⟩

theorem qTent_off {x : ℝ} (h : 1 ≤ |x|) : qTent x = 0 := by
  simp [qTent,max_eq_left (sub_nonpos.mpr h)]

theorem Qspace_cont : Continuous Qspace := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0:ℝ)) (s := fun _ : ℝ => (1:ℝ))
    (f := fun r t => qTent (r*cos (2*π*t)) * qTent (r*sin (2*π*t))) _ continuous_const
  unfold Function.uncurry
  fun_prop

theorem Qspace_zero : Qspace 0 = 1 := by simp [Qspace,qTent]

theorem Qspace_range (r : ℝ) : 0 ≤ Qspace r ∧ Qspace r ≤ 1 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => mul_nonneg (qTent_range _).1 (qTent_range _).1)
  · have hi : IntervalIntegrable
        (fun t => qTent (r*cos (2*π*t)) * qTent (r*sin (2*π*t))) volume 0 1 :=
      (by fun_prop : Continuous
        (fun t => qTent (r*cos (2*π*t)) * qTent (r*sin (2*π*t)))).intervalIntegrable _ _
    have cmp := intervalIntegral.integral_mono_on zero_le_one hi
      (intervalIntegrable_const (c := (1:ℝ))) (fun _ _ =>
        (mul_le_of_le_one_right (qTent_range _).1 (qTent_range _).2).trans (qTent_range _).2)
    simpa [Qspace] using cmp

theorem qTent_prod_off {r : ℝ} (h : √2 ≤ |r|) (θ : ℝ) :
    qTent (r*cos θ) * qTent (r*sin θ) = 0 := by
  have large := (Real.sqrt_le_iff.mp h).2
  rw [sq_abs] at large
  by_cases hx : 1 ≤ |r*cos θ|
  · rw [qTent_off hx,zero_mul]
  by_cases hy : 1 ≤ |r*sin θ|
  · rw [qTent_off hy,mul_zero]
  have bound (x : ℝ) (hx : ¬ 1 ≤ |x|) : x^2 < 1^2 :=
    sq_lt_sq.mpr (by simpa using lt_of_not_ge hx)
  have eq : (r*cos θ)^2 + (r*sin θ)^2 = r^2 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  linarith only [large,eq,bound _ hx,bound _ hy]

theorem Qspace_outside {r : ℝ} (h : √2 ≤ |r|) : Qspace r = 0 := by
  simp only [Qspace,qTent_prod_off h,intervalIntegral.integral_zero]

theorem Qspace_off {r : ℝ} (h : √2 < r) : Qspace r = 0 :=
  Qspace_outside (h.le.trans (le_abs_self _))

theorem Qspace_mass : massFinite Qspace := by
  have cs : HasCompactSupport (fun r => r * Qspace r) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-√2) √2) isCompact_Icc
    intro r hr
    apply abs_le.mp
    by_contra! outside
    exact (Function.mem_support.mp hr) (by simp [Qspace_outside outside.le])
  exact ((continuous_id'.mul Qspace_cont).integrable_of_hasCompactSupport cs).integrableOn

end Thomson.Email
