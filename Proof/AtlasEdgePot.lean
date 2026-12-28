module

public import CompetitorRows

@[expose] public section

/-! A uniform one-cell potential estimate, valid also for incomplete neighborhoods. -/
noncomputable section
namespace Thomson.Competitor
open MeasureTheory Real Set RoundCenter Spherical
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

private theorem cap_scalar {c : ℝ} (hc : c ≤ 1) :
    (∫ x in c..1, (√(2 - 2 * x))⁻¹) = √(2 - 2 * c) := by
  have eq := intervalIntegral.mul_integral_comp_sub_mul (a := c) (b := 1)
    (f := fun t : ℝ => (√t)⁻¹) 2 2
  rw [show (2:ℝ)-2*1=0 by norm_num] at eq
  have id : (∫ t in (0:ℝ)..(2 - 2*c), (√t)⁻¹) =
      ∫ t in (0:ℝ)..(2 - 2*c), t ^ (-(1/2:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : 0 ≤ 2 - 2*c)] at ht
    change (√t)⁻¹ = t ^ (-(1/2:ℝ))
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1]
  rw [id, integral_rpow (.inl (by norm_num)),
    show -(1/2:ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_zero] at eq
  linarith only [eq]

theorem cap_shell (z : Center) {c : ℝ} (lo : -1 ≤ c) (hi : c ≤ 1) :
    pot (round.restrict (slice z c)) z = (1/2)*√(2-2*c) := by
  let f := fun t : ℝ => (√(2-2*t))⁻¹
  have hm : Measurable f :=
    (continuous_const.sub (continuous_const.mul continuous_id)).sqrt.measurable.inv
  have id : K z = fun x => f (height z x) := funext (K_height z)
  rw [pot,id, ← integral_map (height_cont z).measurable.aemeasurable hm.aestronglyMeasurable,
    map_slice z lo, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hi]
  unfold f
  rw [cap_scalar hi]

variable {n : ℕ} {μ ν : Measure Center}

theorem unit_pot (hn : 0 < n) [IsProbabilityMeasure ν] (le : ν ≤ area n) (z : Center) :
    pot ν z ≤ 2 * √(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let c := 1 - 2/(n:ℝ)
  have lo : -1 ≤ c := by
    have h : 2/(n:ℝ) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    unfold c
    linarith
  have hi : c ≤ 1 := sub_le_self _ (by positivity)
  have rad : √(2-2*c) = 2 / √(n:ℝ) := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by positivity),div_pow,Real.sq_sqrt hp.le]
    unfold c
    ring
  have near : (∫ y in slice z c, K z y ∂ν) ≤ √(n:ℝ) := by
    have est := integral_mono_measure (Measure.restrict_mono (Set.Subset.refl (slice z c)) le)
      (Filter.Eventually.of_forall (K_nonneg z)) (area_int z n).restrict
    refine est.trans_eq ?_
    rw [area,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,← pot,cap_shell z lo hi,rad,
      ENNReal.toReal_natCast]
    field_simp
    rw [Real.sq_sqrt hp.le]
  have far : (∫ y in (slice z c)ᶜ, K z y ∂ν) ≤ √(n:ℝ) := by
    have upper : (∫ y in (slice z c)ᶜ, K z y ∂ν) ≤ ∫ _y, √(n:ℝ) ∂ν := by
      refine le_trans (b := ∫ _y in (slice z c)ᶜ, √(n:ℝ) ∂ν) ?_
        (integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun _ => by positivity) (integrable_const _))
      apply integral_mono_ae ((area_int z n).mono_measure le).restrict (integrable_const _)
      filter_upwards [ae_restrict_mem (slice_meas z c).compl] with y hy
      have lt : height z y < c := lt_of_not_ge hy
      rw [K_height]
      have lower : 2/√(n:ℝ) ≤ √(2 - 2*height z y) := by
        rw [← rad]
        exact Real.sqrt_le_sqrt (by linarith)
      exact (inv_anti₀ (by positivity) lower).trans (by rw [inv_div]; linarith [Real.sqrt_nonneg (n:ℝ)])
    simpa using upper
  rw [pot, ← integral_add_compl (slice_meas z c) ((area_int z n).mono_measure le)]
  linarith only [near,far]

theorem unit_pairing (hn : 0 < n) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (le : ν ≤ area n) : pairing μ ν / radius n ≤ 2*scale := by
  have h := integral_mono (pot_int (μ := μ) le) (integrable_const _) (unit_pot hn le)
  rw [integral_const,probReal_univ,one_smul] at h
  apply (div_le_iff₀ (radius_pos hn)).mpr
  refine h.trans_eq ?_
  unfold radius
  have := scale_pos
  field_simp

end Thomson.Competitor

