module

public import Addition

@[expose] public section

/-! # Determining the diagonal norm from off-degree orthogonality

Evaluate the same integral of t P_j(t) P_{j+1}(t) by applying the
three-term recurrence to either factor. This argument uses no
spherical addition formula or basis. -/
noncomputable section
namespace Thomson.ZonalSelf
open MeasureTheory Real Legendre RoundCenter Spherical
attribute [local instance] sphMeas sphBor

private def product (p : Center) (j k : ℕ) :=
  ∫ x, L j (height p x) * L k (height p x) ∂round

private def weighted (p : Center) (j k : ℕ) :=
  ∫ x, (height p x * L j (height p x)) * L k (height p x) ∂round

private theorem weighted_symm (p : Center) (j k : ℕ) :
    weighted p j k = weighted p k j := by
  unfold weighted
  simp_rw [mul_right_comm (height p _) (L j _) (L k _)]

private theorem weighted_next (p : Center) (j k : ℕ) :
    weighted p (j+1) k =
      (((j:ℝ)+2)/(2*j+3)) * product p (j+2) k +
      (((j:ℝ)+1)/(2*j+3)) * product p j k := by
  have hi (a : ℝ) (l : ℕ) :
      Integrable (fun x => a * (L l (height p x) * L k (height p x))) round :=
    integrable (continuous_const.mul (((continuous_L l).comp (height_cont p)).mul
      ((continuous_L k).comp (height_cont p))))
  unfold weighted product
  simp only [mul_L,add_mul,mul_assoc]
  rw [integral_add (hi _ _) (hi _ _),integral_const_mul,integral_const_mul]

private theorem product_zero (p : Center) : product p 0 0 = 1 := by
  simp [product,L,integral_const,probReal_univ]

theorem diag (orth : ∀ j k : ℕ, ∀ p q : Center, j ≠ k →
    (∫ x, L j (height p x) * L k (height q x) ∂round) = 0)
    (j : ℕ) (p : Center) :
    (2*(j:ℝ)+1)*(∫ x, L j (height p x) * L j (height p x) ∂round) = 1 := by
  change (2*(j:ℝ)+1)*product p j j = 1
  have off (j k : ℕ) (ne : j ≠ k) : product p j k = 0 := orth j k p p ne
  induction j with
  | zero => simp [product_zero]
  | succ j ih =>
    have eq := weighted_symm p (j+1) j
    rw [weighted_next, off _ _ (by omega), mul_zero,zero_add] at eq
    cases j with
    | zero =>
      have first : weighted p 0 1 = product p 1 1 := by simp [weighted,product,L]
      rw [first,product_zero] at eq
      norm_num at eq ⊢
      linarith only [eq]
    | succ j =>
      rw [weighted_next,off j (j+1+1) (by omega),mul_zero,add_zero] at eq
      simp only [Nat.cast_succ] at eq ih ⊢
      field_simp at eq
      apply mul_left_cancel₀ (show (j:ℝ)+2 ≠ 0 by positivity)
      linear_combination ((j:ℝ)+2)*ih - eq

end Thomson.ZonalSelf
