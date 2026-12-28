module

public import AtlasCurveJet

@[expose] public section

/-!
# Bounds from velocities and acceleration

Control the derivative of the Coulomb interaction directly in terms
of the separation, the two velocities and the first acceleration. No
third derivative of a parametrized curve is needed.
-/
noncomputable section
namespace Thomson.Competitor
open Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R L P : ℝ}

theorem curve_mixed_kernel_bound {u v a w : E}
    (hR : 0 < R) (hL : 1 ≤ L) (hP : 0 ≤ P) (lo : R/2 ≤ ‖u‖) (hi : ‖u‖ ≤ L*R)
    (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ L) (ha : ‖a‖ ≤ L*P) :
    |mixedKernel ‖u‖ (2 * inner ℝ u v) (2 * (‖v‖^2 + inner ℝ u a))
      (-2 * inner ℝ u w) (-2 * inner ℝ v w) (-2 * inner ℝ a w)| ≤
    1000*(4*L^2)^3*((R^4)⁻¹ + P*(R^3)⁻¹) := by
  have lp := zero_lt_one.trans_le hL
  have cauchy {b c : E} {B C : ℝ} (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C) :
      |inner ℝ b c| ≤ B*C := (abs_real_inner_le_norm b c).trans
    (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb))
  have L2 : 1 ≤ 4*L^2 := by nlinarith only [one_le_pow₀ hL (n := 2)]
  refine mixedKernel_bound hR L2 hP lo ?_ ?_ ?_ ?_ ?_
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [cauchy hi hv,show 0 ≤ L^2*R by positivity]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have b := abs_add_le (‖v‖^2) (inner ℝ u a)
    rw [abs_of_nonneg (sq_nonneg ‖v‖)] at b
    linarith only [b,pow_le_pow_left₀ (norm_nonneg _) hv 2,cauchy hi ha,
      sq_nonneg L,show 0 ≤ L^2*P*R by positivity]
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [cauchy hi hw,show 0 ≤ L^2*R by positivity]
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [cauchy hv hw,sq_nonneg L]
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [cauchy ha hw,show 0 ≤ L^2*P by positivity]

namespace CoulombJet

variable {X X' X'' Y Y' : ℝ → E}
  (dX : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt X (X' x) x)
  (dX' : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt X' (X'' x) x)
  (dY : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt Y (Y' y) y)
  (sep : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, X x - Y y ≠ 0)

theorem curves_mixed_bound {x y : ℝ}
    (hR : 0 < R) (hL : 1 ≤ L) (hP : 0 ≤ P)
    (lo : R/2 ≤ ‖X x - Y y‖) (hi : ‖X x - Y y‖ ≤ L*R)
    (hv : ‖X' x‖ ≤ L) (hw : ‖Y' y‖ ≤ L) (ha : ‖X'' x‖ ≤ L*P) :
    |(curves dX dX' dY sep).mixed x y| ≤
    1000*(4*L^2)^3*((R^4)⁻¹ + P*(R^3)⁻¹) := by
  rw [curves_mixed]
  exact curve_mixed_kernel_bound hR hL hP lo hi hv hw ha

theorem curves_difference_bound (hR : 0 < R) (hL : 1 ≤ L) (hP : 0 ≤ P)
    (distances : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      R/2 ≤ ‖X x - Y y‖ ∧ ‖X x - Y y‖ ≤ L*R)
    (hv : ∀ x ∈ Icc (-1:ℝ) 1, ‖X' x‖ ≤ L)
    (hw : ∀ y ∈ Icc (0:ℝ) 1, ‖Y' y‖ ≤ L)
    (ha : ∀ x ∈ Icc (-1:ℝ) 1, ‖X'' x‖ ≤ L*P) :
    |(curves dX dX' dY sep).difference| ≤ 2000*(4*L^2)^3*((R^4)⁻¹ + P*(R^3)⁻¹) := by
  refine ((curves dX dX' dY sep).difference_bound (C := 1000*(4*L^2)^3*
    ((R^4)⁻¹ + P*(R^3)⁻¹)) ?_).trans_eq (by ring)
  intro x hx y hy
  obtain ⟨lo,hi⟩ := distances x hx y hy
  exact curves_mixed_bound dX dX' dY sep hR hL hP lo hi (hv x hx) (hw y hy) (ha x hx)

include dX dX' dY in
theorem curve_distance_difference (hR : 0 < R) (hL : 1 ≤ L) (hP : 0 ≤ P)
    (distances : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      R/2 ≤ ‖X x - Y y‖ ∧ ‖X x - Y y‖ ≤ L*R)
    (hv : ∀ x ∈ Icc (-1:ℝ) 1, ‖X' x‖ ≤ L)
    (hw : ∀ y ∈ Icc (0:ℝ) 1, ‖Y' y‖ ≤ L)
    (ha : ∀ x ∈ Icc (-1:ℝ) 1, ‖X'' x‖ ≤ L*P) :
    |(‖X 1 - Y 1‖⁻¹ + ‖X (-1) - Y 1‖⁻¹ - 2*‖X 0 - Y 1‖⁻¹) -
      (‖X 1 - Y 0‖⁻¹ + ‖X (-1) - Y 0‖⁻¹ - 2*‖X 0 - Y 0‖⁻¹)| ≤
    2000*(4*L^2)^3*((R^4)⁻¹ + P*(R^3)⁻¹) := by
  have nz : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, X x - Y y ≠ 0 :=
    fun x hx y hy => norm_pos_iff.mp ((half_pos hR).trans_le (distances x hx y hy).1)
  rw [← curves_difference dX dX' dY nz]
  exact curves_difference_bound dX dX' dY nz hR hL hP distances hv hw ha

end CoulombJet
end Thomson.Competitor

