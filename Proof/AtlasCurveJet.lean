module

public import AtlasCoulomb
public import AtlasCoulombBound
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Squared separation for two independent chart curves

Only the first curve is differentiated twice. Squared separation has a
particularly simple xxy derivative, involving just the acceleration of
the first curve and velocity of the second.
-/
noncomputable section
namespace Thomson.Competitor.CoulombJet
open Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X X' X'' Y Y' : ℝ → E}
  (dX : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt X (X' x) x)
  (dX' : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt X' (X'' x) x)
  (dY : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt Y (Y' y) y)
  (sep : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, X x - Y y ≠ 0)

def curves : CoulombJet where
  q x y := ‖X x - Y y‖^2
  qx x y := 2 * inner ℝ (X x - Y y) (X' x)
  qxx x y := 2 * (‖X' x‖^2 + inner ℝ (X x - Y y) (X'' x))
  qy x y := -2 * inner ℝ (X x - Y y) (Y' y)
  qxy x y := -2 * inner ℝ (X' x) (Y' y)
  qxxy x y := -2 * inner ℝ (X'' x) (Y' y)
  pos x hx y hy := sq_pos_of_pos (norm_pos_iff.mpr (sep x hx y hy))
  dx x hx y _ := ((dX x hx).sub_const (Y y)).norm_sq
  dxx x hx y _ := by
    have d := ((dX x hx).sub_const (Y y)).inner ℝ (dX' x hx)
    apply (d.const_mul 2).congr_deriv
    rw [real_inner_self_eq_norm_sq, add_comm]
  dy x _ y hy := by
    apply ((dY y hy).const_sub (X x)).norm_sq.congr_deriv
    rw [inner_neg_right]
    ring
  dxy x _ y hy := by
    have d := ((dY y hy).const_sub (X x)).inner ℝ (hasDerivAt_const y (X' x))
    apply (d.const_mul 2).congr_deriv
    rw [inner_zero_right, zero_add, inner_neg_left, real_inner_comm]
    ring
  dxxy x _ y hy := by
    have d := ((dY y hy).const_sub (X x)).inner ℝ (hasDerivAt_const y (X'' x))
    apply ((d.const_add (‖X' x‖^2)).const_mul 2).congr_deriv
    rw [inner_zero_right, zero_add, inner_neg_left, real_inner_comm]
    ring

theorem curves_value (x y : ℝ) :
    (curves dX dX' dY sep).value x y = ‖X x - Y y‖⁻¹ := by
  change (√(‖X x - Y y‖^2))⁻¹ = _
  rw [Real.sqrt_sq (norm_nonneg _)]

theorem curves_difference :
    (curves dX dX' dY sep).difference =
      (‖X 1 - Y 1‖⁻¹ + ‖X (-1) - Y 1‖⁻¹ - 2*‖X 0 - Y 1‖⁻¹) -
      (‖X 1 - Y 0‖⁻¹ + ‖X (-1) - Y 0‖⁻¹ - 2*‖X 0 - Y 0‖⁻¹) := by
  simp only [difference, curves_value]

theorem curves_mixed (x y : ℝ) :
    (curves dX dX' dY sep).mixed x y =
      mixedKernel ‖X x - Y y‖ (2 * inner ℝ (X x - Y y) (X' x))
        (2 * (‖X' x‖^2 + inner ℝ (X x - Y y) (X'' x)))
        (-2 * inner ℝ (X x - Y y) (Y' y))
        (-2 * inner ℝ (X' x) (Y' y)) (-2 * inner ℝ (X'' x) (Y' y)) := by
  simp only [mixed, curves, Real.sqrt_sq (norm_nonneg _), mixedKernel]

end Thomson.Competitor.CoulombJet

