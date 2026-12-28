module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import GeoGreen
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set Metric
open scoped Topology NNReal

/-- Density of the disk measure, normalized to equal one at the origin for positive radii. -/
def weight (R : ℝ) (x : Plane) := max (R ^ 2 - sq x) 0 / R ^ 2

/-- The compactly supported primitive of the radial weight. -/
def primitive (R : ℝ) (x : Plane) := max (R ^ 2 - sq x) 0 ^ 2 / (2 * R ^ 2)

theorem weight_nonneg (R : ℝ) (x : Plane) : 0 ≤ weight R x :=
  div_nonneg (le_max_right _ _) (sq_nonneg _)

theorem weight_zero {R : ℝ} {x : Plane} (hx : R ^ 2 ≤ sq x) : weight R x = 0 := by
  rw [weight, max_eq_right (sub_nonpos.mpr hx), zero_div]

theorem primitive_weight (R : ℝ) (x : Plane) :
    2 * primitive R x = weight R x * (R ^ 2 - sq x) := by
  unfold primitive weight
  by_cases h : 0 ≤ R ^ 2 - sq x
  · rw [max_eq_left h, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [max_eq_right (le_of_not_ge h)]
    simp

theorem cont_sq : Continuous sq :=
  (continuous_fst.pow 2).add (continuous_snd.pow 2)

theorem weight_cont (R : ℝ) : Continuous (weight R) :=
  ((continuous_const.sub cont_sq).max continuous_const).div_const _

theorem weight_compact (R : ℝ) : HasCompactSupport (weight R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) |R|)
  intro x hx
  apply weight_zero
  by_contra! h
  apply hx
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold sq at h
  exact max_le (sq_le_sq.mp (by linarith [sq_nonneg x.2] : x.1 ^ 2 ≤ R ^ 2))
    (sq_le_sq.mp (by linarith [sq_nonneg x.1] : x.2 ^ 2 ≤ R ^ 2))

theorem primitive_compact (R : ℝ) : HasCompactSupport (primitive R) := by
  refine HasCompactSupport.of_support_subset_isCompact (weight_compact R) ?_
  intro x hx
  apply subset_tsupport
  contrapose! hx
  rw [Function.notMem_support] at hx ⊢
  linarith only [show 2 * primitive R x = 0 by rw [primitive_weight, hx, zero_mul]]

private theorem pos_sq_deriv (s : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max s 0) s := by
  have quad (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [max_eq_right h.le]
    simp only [mul_zero]
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iic_mem_nhds h] with x hx
    simp [max_eq_right (mem_Iic.mp hx)]
  · rw [max_self, mul_zero]
    have l : HasDerivWithinAt (fun x : ℝ => max x 0 ^ 2) 0 (Iic 0) 0 := by
      refine (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr ?_ (by simp)
      intro x hx
      simp [max_eq_right (mem_Iic.mp hx)]
    have r : HasDerivWithinAt (fun x : ℝ => max x 0 ^ 2) 0 (Ici 0) 0 := by
      have h := quad 0
      rw [mul_zero] at h
      refine h.hasDerivWithinAt.congr ?_ (by simp)
      intro x hx
      rw [max_eq_left (mem_Ici.mp hx)]
    exact (l.union r).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [max_eq_left h.le]
    apply (quad s).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds h] with x hx
    rw [max_eq_left (mem_Ici.mp hx)]

def grad (R : ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  weight R x • (-(2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (2 * x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem primitive_deriv (R : ℝ) (x : Plane) :
    HasFDerivAt (primitive R) (grad R x) x := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)
  have h₀ := (hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) x).sub h
  have h₁ := ((pos_sq_deriv (R ^ 2 - sq x)).div_const (2 * R ^ 2)).comp_hasFDerivAt x h₀
  refine h₁.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [grad, weight, div_eq_mul_inv, mul_inv_rev]
  ring

theorem primitive_lipschitz (R : ℝ) : ∃ C : ℝ≥0, LipschitzWith C (primitive R) := by
  have c : Continuous (fderiv ℝ (primitive R)) := by
    have e : fderiv ℝ (primitive R) = grad R :=
      funext fun x => (primitive_deriv R x).fderiv
    rw [e]
    exact (weight_cont R).smul
      (((continuous_const.mul continuous_fst).neg.smul continuous_const).sub
        ((continuous_const.mul continuous_snd).smul continuous_const))
  obtain ⟨C, hC⟩ := ((primitive_compact R).fderiv ℝ).exists_bound_of_continuous c
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_fderiv_le
    (fun x => (primitive_deriv R x).differentiableAt) (fun x => ?_)⟩
  exact (hC x).trans (Real.le_coe_toNNReal C)

def density (R : ℝ) (x : Plane) : ℝ≥0 := ⟨weight R x, weight_nonneg _ _⟩

theorem density_measurable (R : ℝ) : Measurable (density R) :=
  (weight_cont R).measurable.subtype_mk

def disk (R : ℝ) : Measure Plane := volume.withDensity (fun x => ↑(density R x))

theorem disk_integral (R : ℝ) (f : Plane → ℝ) :
    (∫ x, f x ∂disk R) = ∫ x, weight R x * f x := by
  rw [disk, integral_withDensity_eq_integral_smul (density_measurable R)]
  simp only [NNReal.smul_def, smul_eq_mul]
  rfl

theorem disk_integrable {R : ℝ} {f : Plane → ℝ} :
    Integrable f (disk R) ↔ Integrable (fun x => weight R x * f x) := by
  rw [disk, integrable_withDensity_iff_integrable_smul (density_measurable R)]
  simp only [NNReal.smul_def, smul_eq_mul]
  rfl

instance finite_disk (R : ℝ) : IsFiniteMeasure (disk R) := by
  have hi : Integrable (fun _ => (1:ℝ)) (disk R) := by
    rw [disk_integrable]
    simp only [mul_one]
    exact (weight_cont R).integrable_of_hasCompactSupport (weight_compact R)
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

theorem disk_inside (R : ℝ) : ∀ᵐ x ∂disk R, sq x < R ^ 2 := by
  rw [disk, ae_withDensity_iff (density_measurable R).coe_nnreal_ennreal]
  filter_upwards with x hx
  by_contra! h
  apply hx
  rw [ENNReal.coe_eq_zero]
  exact NNReal.eq (weight_zero h)

def turn (x : Plane) : Plane := (-x.2, x.1)
def e₁ : Plane := (1,0)
def e₂ : Plane := (0,1)

def area (Y : Plane → Plane) := jac Y e₁ e₂
def speed (Y : Plane → Plane) (x : Plane) := fderiv ℝ Y x (turn x)

theorem flux_disk (R : ℝ) (Y : Plane → Plane) (x : Plane) :
    flux (primitive R) Y (-e₁) e₂ x - flux (primitive R) Y (-e₂) e₁ x =
      2 * (weight R x * det (Y x) (speed Y x)) := by
  have e : turn x = x.1 • e₂ - x.2 • e₁ := by
    ext <;> simp [turn, e₁, e₂]
  unfold flux speed
  rw [(primitive_deriv R x).fderiv, e, map_sub, map_smul, map_smul]
  simp [grad, det, e₁, e₂]
  ring

/-- The two integrability statements and the weighted identity for an arbitrary
locally developed map. No differentiability or orientation data are required. -/
structure Stokes (R : ℝ) (Y : Plane → Plane) : Prop where
  det_int : Integrable (fun x => det (Y x) (speed Y x)) (disk R)
  area_int : Integrable (fun x => (R ^ 2 - sq x) * area Y x) (disk R)
  stokes : (∫ x, (R ^ 2 - sq x) * area Y x ∂disk R) =
    2 * ∫ x, det (Y x) (speed Y x) ∂disk R

variable {R : ℝ} {K : ℝ≥0} {Y : Plane → Plane}

theorem global_stokes (R : ℝ) (hy : LipschitzWith K Y) : Stokes R Y := by
  obtain ⟨_, h⟩ := primitive_lipschitz R
  obtain ⟨i, j, e⟩ := green h (primitive_compact R) hy e₁ e₂
  have a (x : Plane) : primitive R x * (2 * jac Y e₁ e₂ x) =
      weight R x * ((R ^ 2 - sq x) * area Y x) := by
    unfold area
    rw [← mul_assoc, mul_comm (primitive R x) 2, primitive_weight, mul_assoc]
  simp_rw [a] at i
  simp_rw [flux_disk] at j
  refine ⟨disk_integrable.mpr ?_, disk_integrable.mpr i, ?_⟩
  · simpa using j.div_const 2
  · rw [disk_integral, disk_integral]
    simp_rw [a, flux_disk] at e
    rwa [integral_const_mul] at e

theorem disk_stokes (hy : LipschitzOnWith K Y {x : Plane | sq x < R ^ 2}) : Stokes R Y := by
  obtain ⟨Z, hz, he⟩ := hy.extend_finite_dimension
  obtain ⟨i, j, e⟩ := global_stokes R hz
  have eq : ∀ᵐ x ∂disk R, Z x = Y x ∧ fderiv ℝ Z x = fderiv ℝ Y x := by
    filter_upwards [disk_inside R] with x hx
    have h : Z =ᶠ[𝓝 x] Y := by
      filter_upwards [cont_sq.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      exact (he hy).symm
    exact ⟨h.eq_of_nhds, h.fderiv_eq⟩
  have e₁' : (fun x => det (Z x) (speed Z x)) =ᵐ[disk R] fun x => det (Y x) (speed Y x) := by
    filter_upwards [eq] with x hx
    simp only [speed, hx.1, hx.2]
  have e₂' : (fun x => (R ^ 2 - sq x) * area Z x) =ᵐ[disk R]
      fun x => (R ^ 2 - sq x) * area Y x := by
    filter_upwards [eq] with x hx
    simp only [area, jac, hx.2]
  exact ⟨i.congr e₁', j.congr e₂', (integral_congr_ae e₂').symm.trans
    (e.trans (congrArg (2 * ·) (integral_congr_ae e₁')))⟩

theorem disk_base (R : ℝ) :
    (∫ x, R ^ 2 - sq x ∂disk R) = 2 * ∫ x, sq x ∂disk R := by
  have e := (global_stokes R (LipschitzWith.id (α := Plane))).stokes
  have a (x : Plane) : area id x = 1 := by
    simp [area, jac, e₁, e₂, fderiv_id, det]
  have b (x : Plane) : det (id x) (speed id x) = sq x := by
    simp [det, speed, turn, sq, fderiv_id]
    ring
  simp only [a, b, mul_one] at e
  exact e

theorem weighted_area {δ : Plane → ℝ}
    (hy : LipschitzOnWith K Y {x : Plane | sq x < R ^ 2})
    (hi : Integrable δ (disk R))
    (hd : ∀ᵐ x ∂disk R, 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂disk R, sq (speed Y x) ≤ (1 + δ x) * sq x) :
    WeightedArea (disk R) R id Y (speed Y) (area Y) δ := by
  obtain ⟨i, j, e⟩ := disk_stokes hy
  exact ⟨(disk_inside R).mono fun _ h => h.le, hd, hv, hi, i, j, e, disk_base R⟩

end Thomson.DyadicGeo.DiskMoment.Green

