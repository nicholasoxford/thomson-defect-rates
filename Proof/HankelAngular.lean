module

public import HankelPlane

@[expose] public section

/-! An average over all frequency directions of a plane cosine depends
only on the radial frequency and the distance from the origin. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory

private theorem unit_shift {f : ℝ → ℝ} (cf : Continuous f)
    (period : ∀ x, f (x+1) = f x) (d : ℝ) :
    (∫ t in (0:ℝ)..1, f (t-d)) = ∫ t in (0:ℝ)..1, f t := by
  have first := intervalIntegral.integral_comp_add_right (a := -d) (b := 0) f 1
  simp_rw [period,zero_add,show -d+1 = 1-d by ring] at first
  have int (a b : ℝ) : IntervalIntegrable f volume a b := cf.intervalIntegrable _ _
  rw [intervalIntegral.integral_comp_sub_right f, zero_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (int (-d) 0) (int 0 (1-d)),
    first,add_comm,intervalIntegral.integral_add_adjacent_intervals (int 0 (1-d)) (int _ 1)]

private theorem angular_polar {x y r : ℝ} (hr : 0 ≤ r) (eq : x^2+y^2=r^2) :
    ∃ a : ℝ, x = r*cos a ∧ y = r*sin a := by
  rcases hr.eq_or_lt with zero|pos
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨0,by simp [hx,← zero],by simp [hy]⟩
  have range : x/r ∈ Set.Icc (-1:ℝ) 1 := by
    rw [Set.mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos]
    constructor <;> nlinarith [sq_nonneg y]
  obtain ⟨a,_,e⟩ := surjOn_cos range
  have c : x = r*cos a := by rw [e,mul_div_cancel₀ _ pos.ne']
  have s : y^2 = (r*sin a)^2 := by
    rw [c,mul_pow] at eq
    rw [mul_pow]
    linarith only [eq,congrArg (fun w => r^2*w) (cos_sq_add_sin_sq a)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with ep|en
  · exact ⟨a,c,ep⟩
  · exact ⟨-a,by rw [cos_neg,c],by rw [sin_neg,mul_neg,en]⟩

theorem angular_eval (s x y : ℝ) :
    (∫ t in (0:ℝ)..1, cos ((s*cos (2*π*t))*x + (s*sin (2*π*t))*y)) =
      Jzero (s*√(x^2+y^2)) := by
  let r := √(x^2+y^2)
  obtain ⟨a,hx,hy⟩ := angular_polar (show 0 ≤ r from sqrt_nonneg _)
    (show x^2+y^2 = r^2 from (sq_sqrt (by positivity)).symm)
  let f (t : ℝ) := cos (s*r*cos (2*π*t))
  have per (t : ℝ) : f (t+1) = f t := by
    unfold f
    rw [mul_add,mul_one,cos_add_two_pi]
  have rot (t : ℝ) :
      cos ((s*cos (2*π*t))*x + (s*sin (2*π*t))*y) = f (t-a/(2*π)) := by
    unfold f
    rw [mul_sub,mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0),cos_sub,hx,hy]
    ring_nf
  simp_rw [rot]
  exact unit_shift (by unfold f; fun_prop) per _

end Thomson.Email
