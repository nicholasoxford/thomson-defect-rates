module

public import TriangleTheta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

@[expose] public section

/-!
# Gaussian reciprocity for covolume-one planar lattices

Apply one-dimensional Poisson summation in one lattice direction. The resulting
real mixed sum is symmetric under the exchange of lattice and frequency variables.
-/

noncomputable section
namespace Thomson.Triangle
open Real Competitor.Planar

def fullGaussian (t : ℝ) (i : Index) := exp (-π*t*(2/√3)*form i)

theorem hasSum_fullGaussian {t : ℝ} (ht : 0 < t) :
    HasSum (fullGaussian t) (theta t + 1) := by
  rw [theta_eq]
  have h := (summable ht).hasSum.add (hasSum_ite_eq ((0,0) : Index) (1:ℝ))
  refine h.congr_fun ?_
  intro i
  by_cases hi : i = (0,0)
  · simp [hi,fullGaussian,summand,form]
  · simp [hi,fullGaussian,summand]

namespace Modular

private def gauss (a : ℝ) (n : ℤ) := exp (-π*a*(n:ℝ)^2)

private theorem gauss_sum {a : ℝ} (ha : 0 < a) : Summable (gauss a) := by
  let t := a * √3 / 2
  have ht : 0 < t := by unfold t; positivity
  have inj : Function.Injective (fun n : ℤ => (n,(0:ℤ))) := by simp [Function.Injective]
  refine ((hasSum_fullGaussian ht).summable.comp_injective inj).congr ?_
  intro n
  simp only [Function.comp_apply, fullGaussian, form, gauss, Int.cast_zero]
  congr 1
  unfold t
  field_simp
  ring


private theorem gauss_prod {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Summable (fun i : Index => gauss a i.1 * gauss d i.2) :=
  (gauss_sum ha).mul_of_nonneg (gauss_sum hd) (fun _ => exp_nonneg _) (fun _ => exp_nonneg _)

private def phase (u x : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((-π*u*(n:ℝ)^2 : ℝ) - (2*π*x*(n:ℝ) : ℝ) * Complex.I)

private theorem phase_sum {u : ℝ} (hu : 0 < u) (x : ℝ) : Summable (phase u x) := by
  refine Summable.of_norm_bounded (gauss_sum hu) ?_
  intro n
  simp only [phase,Complex.norm_exp,gauss,Complex.sub_re, Complex.mul_I_re,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero,le_refl]

private theorem phase_re (u x : ℝ) (n : ℤ) :
    (phase u x n).re = gauss u n * cos (2*π*x*(n:ℝ)) := by
  simp only [phase,Complex.exp_re,gauss,Complex.sub_re,Complex.sub_im,Complex.mul_I_re,
    Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero,zero_sub,Real.cos_neg]

private theorem poisson {A : ℝ} (hA : 0 < A) (x : ℝ) :
    (∑' n : ℤ, gauss (1/A) n * cos (2*π*x*(n:ℝ))) =
      √A * ∑' n : ℤ, exp (-π*A*((n:ℝ)+x)^2) := by
  have hu : 0 < 1/A := by positivity
  let u : ℂ := ((1/A : ℝ) : ℂ)
  have h : 0 < u.re := hu
  have hc := Complex.tsum_exp_neg_quadratic h (-Complex.I*x)
  have lhs : (∑' n, phase (1/A) x n) =
      ∑' n : ℤ, Complex.exp (-π * u * n^2 + 2*π*(-Complex.I*x)*n) := by
    apply tsum_congr
    intro n
    unfold phase u
    push_cast
    congr 1
    ring
  have pref : 1 / u ^ (1/2 : ℂ) = (↑(√A) : ℂ) := by
    have s : 1 / √(1/A) = √A := by rw [one_div,one_div, Real.sqrt_inv,inv_inv]
    rw [← s,Real.sqrt_eq_rpow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_cpow hu.le,
      Complex.ofReal_div (1:ℝ) 2,Complex.ofReal_one,Complex.ofReal_ofNat]
  have rhs : (∑' n : ℤ, Complex.exp (-π / u * (n + Complex.I*(-Complex.I*x))^2)) =
      (↑(∑' n : ℤ, exp (-π*A*((n:ℝ)+x)^2)) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
      u, Complex.ofReal_div,Complex.ofReal_one,div_one,div_div_eq_mul_div]
    push_cast
    rfl
  rw [← lhs,pref,rhs,← Complex.ofReal_mul] at hc
  have re := congrArg Complex.re hc
  rw [Complex.ofReal_re,Complex.re_tsum (phase_sum hu x)] at re
  simpa only [phase_re] using re

end Modular
open Modular

def sheared (a b t : ℝ) (i : Index) :=
  exp (-π * t * (a * ((i.1:ℝ) + b * i.2)^2 + (i.2:ℝ)^2 / a))

def thetaFull (a b t : ℝ) := ∑' i, sheared a b t i

theorem sheared_summable {a t : ℝ} (ha : 0 < a) (b : ℝ) (ht : 0 < t) :
    Summable (sheared a b t) := by
  let c := min (a/2) (1 / ((1+2*b^2)*a))
  have hc : 0 < c := by unfold c; positivity
  have h1 : 2*c ≤ a := by linarith only [show c ≤ a/2 from min_le_left _ _]
  have h2 : c*(1+2*b^2) ≤ 1/a := by
    rw [le_div_iff₀ ha, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have bd (m n : ℝ) : c*m^2 + c*n^2 ≤ a*(m+b*n)^2 + n^2/a := by
    rw [show n^2/a = (1/a)*n^2 by ring]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (m+b*n)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg n), mul_nonneg hc.le (sq_nonneg (m+2*b*n))]
  refine Summable.of_nonneg_of_le (fun _ => exp_nonneg _) ?_
    (gauss_prod (mul_pos ht hc) (mul_pos ht hc))
  intro i
  unfold sheared gauss
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (bd i.1 i.2) (mul_pos Real.pi_pos ht).le]


namespace Modular

private def mixed (a b t : ℝ) (i : Index) :=
  gauss (t/a) i.1 * (gauss (1/(t*a)) i.2 * cos (2*π*(b*i.1)*i.2))

private theorem mixed_sum {a t : ℝ} (ha : 0 < a) (b : ℝ) (ht : 0 < t) :
    Summable (mixed a b t) := by
  refine Summable.of_norm_bounded
    (gauss_prod (div_pos ht ha) (one_div_pos.mpr (mul_pos ht ha))) ?_
  intro i
  rw [Real.norm_eq_abs,mixed,← mul_assoc,abs_mul,abs_of_nonneg
    (show 0 ≤ gauss (t/a) i.1 * gauss (1/(t*a)) i.2 from
      mul_nonneg (exp_nonneg _) (exp_nonneg _))]
  exact mul_le_of_le_one_right (mul_nonneg (exp_nonneg _) (exp_nonneg _)) (abs_cos_le_one _)

private theorem mixed_eq {a t : ℝ} (ha : 0 < a) (b : ℝ) (ht : 0 < t) :
    (∑' i, mixed a b t i) = √(t*a) * thetaFull a b t := by
  have h := sheared_summable ha b ht
  have swap : thetaFull a b t = ∑' n : ℤ, ∑' m : ℤ, sheared a b t (m,n) := by
    rw [thetaFull,← (Equiv.prodComm ℤ ℤ).tsum_eq (sheared a b t)]
    exact h.prod_symm.tsum_prod
  rw [(mixed_sum ha b ht).tsum_prod,swap,← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only [mixed]
  rw [tsum_mul_left,poisson (mul_pos ht ha),← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← mul_assoc,mul_comm _ (√(t*a)),mul_assoc]
  congr 1
  unfold gauss sheared
  rw [← Real.exp_add]
  congr 1
  ring

private theorem mixed_swap {a t : ℝ} (ha : 0 < a) (b : ℝ) (ht : 0 < t) (i : Index) :
    mixed a b (1/t) i.swap = mixed a b t i := by
  simp only [mixed,Prod.fst_swap,Prod.snd_swap,
    show 1/t/a = 1/(t*a) by ring,
    show 1/(1/t*a) = t/a by field_simp,
    show 2*π*(b*i.2)*i.1 = 2*π*(b*i.1)*i.2 by ring]
  ring

end Modular

/-- Gaussian reciprocity for the determinant-one form
a(m+bn)² + n²/a, valid for arbitrary real shear b. -/
theorem modular_full {a t : ℝ} (ha : 0 < a) (b : ℝ) (ht : 0 < t) :
    thetaFull a b t = thetaFull a b (1/t) / t := by
  have h : (∑' i, mixed a b t i) = ∑' i, mixed a b (1/t) i := by
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (mixed a b (1/t))]
    exact tsum_congr fun i => (mixed_swap ha b ht i).symm
  rw [mixed_eq ha b ht,mixed_eq ha b (one_div_pos.mpr ht)] at h
  have sq : √(t*a) = t * √(1/t*a) := by
    calc
      _ = √(t^2 * (1/t*a)) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [sq,mul_comm t, mul_assoc] at h
  have eq := mul_left_cancel₀ (show √(1/t*a) ≠ 0 by positivity) h
  rw [eq_div_iff ht.ne',mul_comm]
  exact eq

theorem full_triangular {t : ℝ} (ht : 0 < t) :
    thetaFull (2/√3) (1/2) t = theta t + 1 := by
  rw [← (hasSum_fullGaussian ht).tsum_eq,thetaFull]
  apply tsum_congr
  intro i
  unfold sheared fullGaussian form
  congr 1
  field_simp
  rw [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  ring

theorem modular (t : ℝ) (ht : 0 < t) : theta t + 1 = (theta (1 / t) + 1) / t := by
  rw [← full_triangular ht,← full_triangular (one_div_pos.mpr ht)]
  exact modular_full (by positivity) _ ht

end Thomson.Triangle
