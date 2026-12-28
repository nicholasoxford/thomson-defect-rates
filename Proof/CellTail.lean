module

public import TriangleTheta
public import CellKernel
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Summable Coulomb tails on the triangular lattice

To control a two-dimensional inverse cube, dominate it by a product of
two one-dimensional p-series. The shifts by one keep the bound valid on
both axes. At the origin the kernel itself is zero.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real Filter

private def weight (m : ℤ) := ((√(|(m:ℝ)|+1))⁻¹)^3

private theorem weight_nonneg (m : ℤ) : 0 ≤ weight m := by
  unfold weight
  positivity

private theorem weight_summable : Summable weight := by
  have h : Summable (fun n : ℕ => 1 / |(n:ℝ)+1| ^ (3/2:ℝ)) :=
    (Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)
  apply Summable.of_nat_of_neg
  all_goals
    refine h.congr fun n => ?_
    simp only [weight, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast,
      abs_of_nonneg (show 0 ≤ (n:ℝ) + 1 by positivity), one_div, inv_pow,
      show (3/2:ℝ) = (1/2:ℝ)*(3:ℕ) by norm_num,
      Real.rpow_mul_natCast (show 0 ≤ (n:ℝ) + 1 by positivity), Real.sqrt_eq_rpow]

private theorem product_le {i : Index} (hi : i ≠ (0,0)) :
    (|(i.1:ℝ)|+1) * (|(i.2:ℝ)|+1) ≤ 4 * quad Strain.zero (site (√(2/√3)) i) := by
  have scale : 1 ≤ (2:ℝ)/√3 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have lo := Triangle.form_one hi
  have lower := le_mul_of_one_le_left (zero_le_one.trans lo) scale
  have l : (i.1:ℝ)^2 + (i.2:ℝ)^2 ≤ 2 * Triangle.form i := by
    unfold Triangle.form
    linarith only [sq_nonneg ((i.1:ℝ) + i.2)]
  have bound (x y : ℝ) : (|x|+1) * (|y|+1) ≤ x^2 + y^2 + 2 := by
    linarith only [sq_nonneg (|x|-|y|), sq_nonneg (|x|-1), sq_nonneg (|y|-1),
      sq_abs x, sq_abs y]
  rw [quad_zero, Triangle.site_sq]
  linarith only [lo, lower, l, bound i.1 i.2]

private theorem cube_bound (i : Index) :
    (kernel Strain.zero (site (√(2/√3)) i))^3 ≤ 8 * (weight i.1 * weight i.2) := by
  by_cases hi : i = (0,0)
  · subst i
    norm_num [kernel, site, weight]
  have h := Real.sqrt_le_sqrt (product_le hi)
  rw [sqrt_mul (by positivity),sqrt_mul (by norm_num),
    show √(4:ℝ) = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at h
  have d := one_div_le_one_div_of_le (by positivity) h
  rw [one_div,one_div,mul_inv_rev,mul_inv_rev] at d
  have h' : kernel Strain.zero (site (√(2/√3)) i) ≤
      2 * ((√(|(i.1:ℝ)|+1))⁻¹ * (√(|(i.2:ℝ)|+1))⁻¹) := by
    change (√(quad Strain.zero (site (√(2/√3)) i)))⁻¹ ≤ _
    linarith only [d]
  convert pow_le_pow_left₀ (by unfold kernel; positivity) h' 3 using 1
  unfold weight
  ring

theorem site_cube_summable :
    Summable (fun i : Index => (kernel Strain.zero (site (√(2/√3)) i))^3) := by
  have h := weight_summable.mul_of_nonneg weight_summable weight_nonneg weight_nonneg
  apply Summable.of_nonneg_of_le _ cube_bound (h.mul_left 8)
  intro i
  unfold kernel
  positivity

theorem site_far (R : ℝ) :
    ∀ᶠ i : Index in cofinite, R ≤ quad Strain.zero (site (√(2/√3)) i) := by
  have h := (Triangle.summable zero_lt_one).tendsto_cofinite_zero
  filter_upwards [h.eventually_le_const (Real.exp_pos (-π * R)),
    eventually_cofinite_ne (0,0)] with i hi hn
  rw [Triangle.summand, ite_eq_right hn, Real.exp_le_exp, mul_one,
    mul_assoc (-π)] at hi
  rw [quad_zero, Triangle.site_sq]
  by_contra! hlt
  exact (not_lt_of_ge hi) (mul_lt_mul_of_neg_left hlt (neg_lt_zero.mpr Real.pi_pos))

end Thomson.Competitor.Planar

