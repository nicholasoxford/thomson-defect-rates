module

public import CompactQ
public import CompactSpatial

@[expose] public section

/-!
# Real Fourier factorization of the compact product

The factorization uses the angle addition identity. Both sine factors
have integral zero by oddness, and the cosine integrals are the explicit
one-dimensional symbols, including the removable singularity at zero.
-/

noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory

private theorem tent_out {x : ℝ} (hx : x ∉ Icc (-1:ℝ) 1) : qTent x = 0 := by
  exact qTent_off (le_of_not_ge (fun h => hx (abs_le.mp h)))

theorem tent_mul_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => qTent x * f x) := by
  have supp : Function.support (fun x => qTent x * f x) ⊆ Icc (-1:ℝ) 1 :=
    Function.support_subset_iff'.mpr fun x hx => by simp [tent_out hx]
  apply (integrableOn_iff_integrable_of_support_subset supp).mp
  exact (qTent_cont.mul hf).integrableOn_Icc

theorem qTent_pair_integrable :
    Integrable (fun p : ℝ × ℝ => qTent p.1 * qTent p.2) := by
  have hi : Integrable qTent := by
    simpa using tent_mul_integrable (continuous_const (y := (1:ℝ)))
  rw [Measure.volume_eq_prod]
  exact hi.mul_prod hi

private theorem fold_tent {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, qTent x * f x) = ∫ x in (0:ℝ)..1, (1-x)^2 * (f (-x) + f x) := by
  let g (x : ℝ) := qTent x * f x
  have c : Continuous g := qTent_cont.mul hf
  have z (x : ℝ) (hx : x ∉ Icc (-1:ℝ) 1) : g x = 0 := by simp [g,tent_out hx]
  have rev : (∫ x in (0:ℝ)..1, g (-x)) = ∫ x in (-1:ℝ)..0, g x := by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
  change (∫ x, g x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-1) 0)
      (c.intervalIntegrable 0 1), ← rev]
  have revc : Continuous (fun x => g (-x)) := c.comp continuous_id'.neg
  rw [← intervalIntegral.integral_add (revc.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [g, qTent, abs_neg,abs_of_nonneg hx.1,max_eq_right (sub_nonneg.mpr hx.2),mul_add]

theorem qHat_cos (u : ℝ) : qHat u = ∫ x, qTent x * cos (u*x) := by
  rw [qHat_integral, fold_tent (f := fun x => cos (u*x)) (by fun_prop)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [mul_neg,cos_neg]
  ring

theorem qTent_sin (u : ℝ) : (∫ x, qTent x * sin (u*x)) = 0 := by
  rw [fold_tent (f := fun x => sin (u*x)) (by fun_prop)]
  simp [mul_neg,sin_neg]

theorem qHat_pair (u v : ℝ) :
    qHat u * qHat v = ∫ p : ℝ × ℝ, qTent p.1 * qTent p.2 * cos (u*p.1 + v*p.2) := by
  let c (a x : ℝ) := qTent x * cos (a*x)
  let b (a x : ℝ) := qTent x * sin (a*x)
  have hc (a : ℝ) : Integrable (c a) :=
    tent_mul_integrable (f := fun x => cos (a*x)) (by fun_prop)
  have hb (a : ℝ) : Integrable (b a) :=
    tent_mul_integrable (f := fun x => sin (a*x)) (by fun_prop)
  have ident (p : ℝ × ℝ) : qTent p.1 * qTent p.2 * cos (u*p.1 + v*p.2) =
      c u p.1 * c v p.2 - b u p.1 * b v p.2 := by
    unfold c b
    rw [cos_add]
    ring
  simp only [ident]
  rw [Measure.volume_eq_prod, integral_sub ((hc u).mul_prod (hc v)) ((hb u).mul_prod (hb v)),
    integral_prod_mul, integral_prod_mul]
  unfold b c
  rw [qTent_sin,zero_mul,sub_zero,← qHat_cos,← qHat_cos]

end Thomson.Email
