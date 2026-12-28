module

public import AtlasDiskTaylor

@[expose] public section

/-! # A relative comparison that also covers coincident points -/
noncomputable section
namespace Thomson.Competitor
open Real Planar Filter Topology Set Metric MeasureTheory

namespace DiskTaylor
variable {F : Vec → Point} {d H L : ℝ} {v : Index} {x y : Vec}

theorem linear_lower {g : Strain} {A : Vec →L[ℝ] Point} (small : g.norm2 ≤ 1/16)
    (metric : ∀ x, ‖A x‖^2 = quad g x) (x : Vec) :
    ‖x‖ ≤ 2*‖A x‖ ∧ ‖A x‖ ≤ 2*‖x‖ := by
  have b := quad_bounds small x
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,metric]
    linarith only [(qnorm x).1,b.1,sq_nonneg ‖x‖]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [metric]
    linarith only [(qnorm x).2,b.2]

theorem relative {r s a e T : ℝ} (ha : 0 ≤ a) (c : a ≤ 2*s)
    (hp : 0 ≤ T) (he : 4*e ≤ T) (small : T ≤ 1) (h : |r-s| ≤ e*a) :
    |r-s| ≤ T * min r s := by
  have g := mul_le_mul_of_nonneg_right he ha
  have aa : a ≤ 4*min r s := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    exact le_min (by linarith only [g,mul_le_mul_of_nonneg_right small ha,(abs_le.mp h).1,c])
      (by linarith only [ha,c])
  linarith only [h,g,mul_le_mul_of_nonneg_left aa hp]


theorem near_bound (t : DiskTaylor F d H L) {g : Strain} (small : g.norm2 ≤ 1/16)
    (metric : ∀ x, ‖fderiv ℝ F 0 x‖^2 = quad g x)
    (hx : ‖x‖ ≤ 13*L) (hy : ‖y‖ ≤ 13*L) :
    |‖F x-F y‖ - ‖fderiv ℝ F 0 (x-y)‖| ≤
      L^2/d^2 * min ‖F x-F y‖ ‖fderiv ℝ F 0 (x-y)‖ := by
  have pos := t.pos
  have le : 0 ≤ L := by linarith only [t.size]
  have sz : L ≤ d := by linarith only [le,t.deep]
  have up : L^2 / d^2 ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_left₀ le sz 2) (sq_nonneg d)
  have e : 4*(H/d^2*(13*L)) ≤ L^2/d^2 := by
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_right t.cost le,sq_nonneg L]) (sq_nonneg d)
  have room : 13*L ≤ d/65536 := by linarith only [t.deep,le]
  exact relative (norm_nonneg _) (linear_lower small metric (x-y)).1
    (by positivity) e up ((abs_norm_sub_norm_le _ _).trans (t.diff_error room hx hy))

end DiskTaylor
end Thomson.Competitor

