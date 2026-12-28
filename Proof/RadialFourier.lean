module

public import HankelGaussian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Fourier.FourierTransform

@[expose] public section

/-!
# Planar radial Fourier transform on the real axis

The Fourier character uses cycles per unit length. The Hankel variable is
angular frequency and the angular integral defining `Jzero` is an average.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set
open scoped FourierTransform

theorem radial_integrable_iff {g : ℝ → ℝ} :
    Integrable (fun z : ℂ => g ‖z‖) ↔ massFinite g := by
  simpa [massFinite, Complex.finrank_real_complex, smul_eq_mul] using
    (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := g))

private def radialPolar (g : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) :=
  cos ((s*p.1)*cos p.2) * (p.1 * g p.1)

private theorem radialPolar_int {g : ℝ → ℝ} (hg : massFinite g) (s : ℝ) :
    IntegrableOn (radialPolar g s) (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
  have ht : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-π) π) :=
    integrableOn_const measure_Ioo_lt_top.ne
  unfold massFinite IntegrableOn at hg
  unfold IntegrableOn at ht ⊢
  have h := hg.mul_prod ht
  simp only [mul_one] at h
  rw [← Measure.prod_restrict]
  refine Integrable.bdd_mul (c := 1) (f := fun p : ℝ × ℝ => cos ((s*p.1)*cos p.2))
    h (by fun_prop) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact abs_cos_le_one _

private theorem radial_cosine {g : ℝ → ℝ} (hg : massFinite g) (s : ℝ) :
    (∫ z : ℂ, g ‖z‖ * cos (s*z.re)) = 2*π*hankel g s := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, radialPolar g s p ∂volume.prod volume := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hr : 0 < p.1 := hp.1
      dsimp only
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr, Complex.polarCoord_symm_apply]
      simp only [smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, add_zero, radialPolar, mul_assoc]
      ring
    _ = _ := by
      rw [setIntegral_prod _ (radialPolar_int hg s), hankel, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      simp only [radialPolar, integral_mul_const, Jzero_angular]
      ring

/-- The real part of the Fourier transform of a real radial function in dimension two. -/
theorem radial_fourier {g : ℝ → ℝ} (hg : massFinite g) (w : ℝ) :
    (𝓕 (fun z : ℂ => (g ‖z‖ : ℂ)) (w : ℂ)).re = 2*π*hankel g (2*π*w) := by
  have hi : Integrable (fun z : ℂ => (g ‖z‖ : ℂ)) := (radial_integrable_iff.mpr hg).ofReal
  have conv := (Real.fourierIntegral_convergent_iff (w : ℂ)).mpr hi
  rw [Real.fourier_eq, ← radial_cosine hg]
  refine (integral_re conv).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  change (Complex.exp (↑(2*π*(-inner ℝ z (w:ℂ))) * Complex.I) * (g ‖z‖ : ℂ)).re = _
  rw [mul_comm (Complex.exp _), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.inner, Complex.re_ofReal_mul, Complex.conj_re, mul_neg, cos_neg, mul_assoc (2*π) w z.re]

end Thomson.Email
