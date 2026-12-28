module

public import GeoGreenSegment
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal Real

variable {R : ℝ}

private theorem radial_integral (hR : 0 < R) :
    (∫ r in Ioi (0:ℝ), r * (max (R^2-r^2) 0 / R^2)) = R^2 / 4 := by
  let f (r : ℝ) := r * ((R^2-r^2) / R^2)
  let F (r : ℝ) := (2*R^2*r^2 - r^4) / (4*R^2)
  have d (x : ℝ) : HasDerivAt F (f x) x := by
    have h := ((((hasDerivAt_id' x).pow 2).const_mul (2*R^2)).sub
      ((hasDerivAt_id' x).pow 4)).div_const (4*R^2)
    apply h.congr_deriv
    simp [f]
    ring
  have i : IntervalIntegrable f volume 0 R := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have e : (Ioi 0).indicator (fun r : ℝ => r * (max (R^2-r^2) 0 / R^2)) =
      (Ioc 0 R).indicator f := by
    funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (mem_Ioi.mpr hr)]
      by_cases h : r ≤ R
      · rw [indicator_of_mem (mem_Ioc.mpr ⟨hr, h⟩), max_eq_left
          (sub_nonneg.mpr (pow_le_pow_left₀ hr.le h _))]
      · have q := pow_le_pow_left₀ hR.le (le_of_not_ge h) 2
        rw [indicator_of_notMem (show r ∉ Ioc 0 R from fun m => h m.2),
          max_eq_right (sub_nonpos.mpr q), zero_div, mul_zero]
    · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr),
        indicator_of_notMem (show r ∉ Ioc 0 R from fun m => hr m.1)]
  rw [← integral_indicator measurableSet_Ioi, e, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) i]
  unfold F
  field_simp
  ring

theorem exact_mass (hR : 0 < R) : (disk R).real univ = π * R^2 / 2 := by
  rw [disk_mass, ← integral_comp_polarCoord_symm]
  have eq (p : ℝ × ℝ) : sq (polarCoord.symm p) = p.1^2 := by
    rw [polarCoord_symm_apply]
    unfold sq
    simp only [mul_pow]
    rw [← mul_add, add_comm (Real.cos _ ^ 2), Real.sin_sq_add_cos_sq, mul_one]
  calc
    _ = (∫ r in Ioi (0:ℝ), r * (max (R^2-r^2) 0 / R^2)) *
        ∫ _ in Ioo (-π) π, (1:ℝ) := by
      rw [← setIntegral_prod_mul]
      simp only [weight, eq, smul_eq_mul, mul_one]
      rfl
    _ = _ := by
      rw [radial_integral hR, setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
        max_eq_left (by linarith [Real.pi_pos] : 0 ≤ π - -π)]
      ring

theorem half_weight (hR : 0 < R) {x : Plane} (hx : x ∈ interior (R/2)) :
    3 / 4 ≤ weight R x := by
  change sq x < (R/2)^2 at hx
  rw [weight, le_div_iff₀ (by positivity : 0 < R^2)]
  exact le_trans (by linarith only [hx]) (le_max_left _ _)

theorem half_le (hR : 0 < R) :
    volume.restrict (interior (R/2)) ≤ ENNReal.ofReal (4/3) • disk R := by
  rw [← withDensity_indicator_one (measurable_interior _), disk,
    ← withDensity_smul _ (density_measurable R).coe_nnreal_ennreal]
  apply withDensity_mono
  filter_upwards with x
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ interior (R/2)
  · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
      (by norm_num : (0:ℝ) ≤ 4/3), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    change 1 ≤ 4 / 3 * weight R x
    linarith only [half_weight hR hx]
  · rw [indicator_of_notMem hx]
    exact bot_le

theorem half_prod_le (hR : 0 < R) :
    (volume.restrict (interior (R/2))).prod (volume.restrict (interior (R/2))) ≤
      ENNReal.ofReal (16/9) • (disk R).prod (disk R) := by
  have h := Measure.prod_mono (half_le hR) (half_le hR)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3)] at h
  norm_num at h ⊢
  exact h

/-- The inner half-disk estimate with the exact constant of WeightedDisk (1).
Only Lipschitz regularity on the open disk is needed. The determinant is signed. -/
theorem half_pair {K : ℝ≥0} {Y : Plane → Plane} {δ : Plane → ℝ}
    (hR : 0 < R) (hy : LipschitzOnWith K Y (interior R))
    (hi : IntegrableOn δ (interior R))
    (hn : 0 ≤ᵐ[volume.restrict (interior R)] δ)
    (hd : ∀ᵐ x ∂volume.restrict (interior R), 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂volume.restrict (interior R), ∀ v,
      sq (fderiv ℝ Y x v) ≤ (1 + δ x) * sq v) :
    Integrable (fun z => |pair Y z - pair id z|)
      ((volume.restrict (interior (R/2))).prod (volume.restrict (interior (R/2)))) ∧
    (∫ z, |pair Y z - pair id z|
      ∂(volume.restrict (interior (R/2))).prod (volume.restrict (interior (R/2)))) ≤
      272 * π / 9 * R ^ 4 * ∫ x in interior R, δ x := by
  have ip : Integrable (pair id) ((disk R).prod (disk R)) :=
    pair_integrable LipschitzWith.id.lipschitzOnWith
  have i := ((pair_integrable hy).sub ip).abs.smul_measure
    (ENNReal.ofReal_ne_top (r := 16/9))
  refine ⟨i.mono_measure (half_prod_le hR), ?_⟩
  refine (integral_mono_measure (half_prod_le hR) (ae_of_all _ fun _ => abs_nonneg _) i).trans ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 16/9)]
  refine (mul_le_mul_of_nonneg_left (full_pair hR hy hi hn hd hv) (by norm_num : (0:ℝ) ≤ 16/9)).trans ?_
  rw [exact_mass hR]
  exact le_of_eq (by ring)

end Thomson.DyadicGeo.DiskMoment.Green

#print axioms Thomson.DyadicGeo.DiskMoment.Green.half_pair
