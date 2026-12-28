module

public import AtlasCurveJet
public import AtlasCoulombPerturb

@[expose] public section

/-!
# Perturbing the mixed Coulomb derivative in ambient vector coordinates

The reference chart is affine. The error in each first derivative
costs one power of distance and the error in position costs two.
These bounds yield a summable inverse-cube perturbation.
-/
noncomputable section
namespace Thomson.Competitor
open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R L P : ℝ}

private theorem inner_size {u v : E} {A B : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) :
    |inner ℝ u v| ≤ A*B :=
  (abs_real_inner_le_norm u v).trans
    (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

private theorem inner_change {x x' y y' : E} {A B C D : ℝ}
    (hx : ‖x'‖ ≤ A) (hy : ‖y‖ ≤ B) (dx : ‖x-x'‖ ≤ C) (dy : ‖y-y'‖ ≤ D) :
    |inner ℝ x y - inner ℝ x' y'| ≤ C*B + A*D := by
  have h : inner ℝ x y - inner ℝ x' y' =
      inner ℝ (x-x') y + inner ℝ x' (y-y') := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (inner_size dx hy) (inner_size hx dy))

theorem curve_mixed_kernel_perturb {u v a w u' v' w' : E}
    (hR : 0 < R) (hL : 1 ≤ L) (hP : 0 ≤ P) (hPR : P*R ≤ 1)
    (lo : R/2 ≤ ‖u‖) (hi : ‖u‖ ≤ L*R) (lo' : R/2 ≤ ‖u'‖) (hi' : ‖u'‖ ≤ L*R)
    (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ L) (hv' : ‖v'‖ ≤ L) (hw' : ‖w'‖ ≤ L)
    (du : ‖u-u'‖ ≤ L*P*R^2) (dv : ‖v-v'‖ ≤ L*P*R) (dw : ‖w-w'‖ ≤ L*P*R)
    (ha : ‖a‖ ≤ L*P) :
    |mixedKernel ‖u‖ (2 * inner ℝ u v) (2 * (‖v‖^2 + inner ℝ u a))
      (-2 * inner ℝ u w) (-2 * inner ℝ v w) (-2 * inner ℝ a w) -
     mixedKernel ‖u'‖ (2 * inner ℝ u' v') (2 * (‖v'‖^2 + inner ℝ u' (0:E)))
      (-2 * inner ℝ u' w') (-2 * inner ℝ v' w') (-2 * inner ℝ (0:E) w')| ≤
      100000 * (16*L^2)^4 * P * (R^3)⁻¹ := by
  have lp := zero_lt_one.trans_le hL
  have h2 : 1 ≤ 16*L^2 := by linarith only [one_le_pow₀ hL (n := 2)]
  have one : L ≤ 16 * L^2 := by nlinarith only [hL,sq_nonneg L]
  have dr : |‖u‖-‖u'‖| ≤ 16*L^2*P*R^2 :=
    (abs_norm_sub_norm_le u u').trans
      (du.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right one hP) (sq_nonneg _)))
  have d2 : |‖v‖^2 - ‖v'‖^2| ≤ L*P*R*L + L*(L*P*R) := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    exact inner_change hv' hv dv dv
  have dal : |(‖v‖^2 + inner ℝ u a) - ‖v'‖^2| ≤ 3*L^2*P*R := by
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add d2 (inner_size hi ha)).trans_eq (by ring))
  have acc : |‖v‖^2 + inner ℝ u a| ≤ 2*L^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg ‖v‖)]
    linarith only [pow_le_pow_left₀ (norm_nonneg v) hv 2,inner_size hi ha,
      mul_le_mul_of_nonneg_left hPR (sq_nonneg L)]
  rw [inner_zero_right,add_zero,inner_zero_left,mul_zero]
  refine mixedKernel_perturb hR h2 hP lo lo' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ dr ?_ ?_ ?_ ?_ ?_
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_size hi hv,show 0 ≤ L^2*R by positivity]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [acc,sq_nonneg L]
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_size hi hw,show 0 ≤ L^2*R by positivity]
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_size hv hw,sq_nonneg L]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_size hi' hv',show 0 ≤ L^2*R by positivity]
  · rw [abs_of_nonneg (by positivity : 0 ≤ 2*‖v'‖^2)]
    linarith only [pow_le_pow_left₀ (norm_nonneg v') hv' 2,sq_nonneg L]
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_size hi' hw',show 0 ≤ L^2*R by positivity]
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_size hv' hw',sq_nonneg L]
  · rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_change hi' hv du dv,show 0 ≤ L^2*P*R^2 by positivity]
  · rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [dal,show 0 ≤ L^2*P*R by positivity]
  · rw [← mul_sub,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_change hi' hw du dw,show 0 ≤ L^2*P*R^2 by positivity]
  · rw [← mul_sub,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_change hv' hw dv dw,show 0 ≤ L^2*P*R by positivity]
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [inner_size ha hw,show 0 ≤ L^2*P by positivity]

end Thomson.Competitor
