module

public import CompactSpatial
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

/-!
# Polar normalization of the compact correction

The square product has angular period π. Shifting the polar-coordinate
angle by π puts its integral on [0,2π], which gives 2π times the
normalized average in Qspace.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

theorem Qspace_angular (r : ℝ) :
    (∫ θ in Ioo (-π) π, qTent (r*cos θ) * qTent (r*sin θ)) = 2*π * Qspace r := by
  let f := fun θ => qTent (r*cos θ) * qTent (r*sin θ)
  have shift (θ : ℝ) : f (θ + π) = f θ := by
    simp [f,cos_add_pi,sin_add_pi,qTent]
  have eq := intervalIntegral.integral_comp_add_right (a := -π) (b := π) f π
  simp only [shift, neg_add_cancel, ← two_mul] at eq
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
  change (∫ θ in (-π)..π, f θ) = 2*π * (∫ t in (0:ℝ)..1, f (2*π*t))
  have hp : 2*π ≠ 0 := by positivity
  rw [eq, intervalIntegral.integral_comp_mul_left f hp,smul_eq_mul,mul_zero,
    mul_one,mul_inv_cancel_left₀ hp]

private def polarProduct (s : ℝ) (p : ℝ × ℝ) :=
  Jzero (s*p.1) * p.1 * (qTent (p.1*cos p.2) * qTent (p.1*sin p.2))

private theorem polar_integrable (s : ℝ) : IntegrableOn (polarProduct s)
    (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
  let box := Icc (0:ℝ) (√2) ×ˢ Icc (-π) π
  have hc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have ct : Continuous (polarProduct s) := by
    unfold polarProduct
    exact ((Jzero_cont.comp (continuous_const.mul continuous_fst)).mul
      continuous_fst).mul (by fun_prop)
  have hb : IntegrableOn (polarProduct s) box (volume.prod volume) :=
    ct.continuousOn.integrableOn_compact hc
  have eq : EqOn (polarProduct s) (box.indicator (polarProduct s)) (Ioi 0 ×ˢ Ioo (-π) π) := by
    rintro ⟨r,θ⟩ ⟨(hr : 0 < r),(ht : θ ∈ Ioo (-π) π)⟩
    by_cases h : r ≤ √2
    · exact (indicator_of_mem (show (r,θ) ∈ box from
        ⟨⟨hr.le,h⟩,ht.1.le,ht.2.le⟩) _).symm
    · rw [indicator_of_notMem (show (r,θ) ∉ box from fun he => h he.1.2)]
      simp [polarProduct,qTent_prod_off ((le_of_not_ge h).trans (le_abs_self r))]
  exact (integrableOn_congr_fun eq (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
    ((integrable_indicator_iff hc.measurableSet).mpr hb).integrableOn

theorem spatial_polar (s : ℝ) :
    (∫ p : ℝ × ℝ, qTent p.1 * qTent p.2 * Jzero (s*√(p.1^2+p.2^2))) =
      2*π*hankel Qspace s := by
  rw [← integral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, polarProduct s p ∂volume.prod volume := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      rintro ⟨r,θ⟩ ⟨(hr : 0 < r),_⟩
      have norm : √((r*cos θ)^2+(r*sin θ)^2) = r := by
        rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sqrt_sq hr.le]
      simp only [polarCoord_symm_apply,smul_eq_mul,polarProduct,norm]
      ring
    _ = _ := by
      rw [setIntegral_prod _ (polar_integrable s),hankel,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      simp only [polarProduct,integral_const_mul,Qspace_angular]
      ring

end Thomson.Email
