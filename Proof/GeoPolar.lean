module

public import GeoVelocity
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# Unit phase of a nonvanishing complex coordinate

The derivative of the positive normalizing factor changes only the
real part of the logarithmic derivative. The sixth power of the unit
phase is independent of changes by a sixth root of unity.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Topology

def polarUnit (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem polarUnit_norm {z : ℂ} (hz : z ≠ 0) : ‖polarUnit z‖ = 1 := by
  rw [polarUnit,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

theorem polarUnit_sixth {ζ : ℂ} (hζ : ζ ^ 6 = 1) (z : ℂ) :
    polarUnit (ζ*z) = ζ * polarUnit z := by
  rw [polarUnit,norm_mul,Complex.norm_eq_one_of_pow_eq_one hζ (by decide),one_mul,
    polarUnit,mul_div_assoc]

theorem polarUnit_sixth_pow {ζ : ℂ} (hζ : ζ ^ 6 = 1) (z : ℂ) :
    polarUnit (ζ*z) ^ 6 = polarUnit z ^ 6 := by
  rw [polarUnit_sixth hζ,mul_pow,hζ,one_mul]

variable {f : ℝ → ℂ} {w : ℂ} {s : ℝ}

theorem polarUnit_near (df : HasDerivAt f w s) (nz : f s ≠ 0) :
    ∀ᶠ t in 𝓝 s, ‖polarUnit (f t)‖ = 1 := by
  filter_upwards [df.continuousAt.eventually_ne nz] with t ht
  exact polarUnit_norm ht

theorem polarUnit_deriv (df : HasDerivAt f w s) (nz : f s ≠ 0) :
    HasDerivAt (fun t => polarUnit (f t))
      (Complex.I * (((w / f s).im : ℝ) : ℂ) * polarUnit (f s)) s := by
  let d := deriv (fun t => ‖f t‖) s
  have dn : HasDerivAt (fun t => (‖f t‖ : ℂ)) (d : ℂ) s :=
    (df.differentiableAt.norm ℝ nz).hasDerivAt.ofReal_comp
  have h : (‖f s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)
  let a := w / f s - (↑(d / ‖f s‖) : ℂ)
  have dv : HasDerivAt (fun t => polarUnit (f t)) (a * polarUnit (f s)) s := by
    apply (df.fun_div dn h).congr_deriv
    unfold a polarUnit
    rw [Complex.ofReal_div]
    field_simp
  have eq : star (polarUnit (f s)) * (a * polarUnit (f s)) = a := by
    rw [mul_left_comm,Complex.star_def,Complex.conj_mul',polarUnit_norm nz,
      Complex.ofReal_one,one_pow,mul_one]
  have im : a.im = (w / f s).im := by
    unfold a
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero]
  refine dv.congr_deriv ?_
  have e := unit_velocity dv (polarUnit_near df nz)
  rw [eq,im] at e
  exact e

end Thomson.DyadicGeo
