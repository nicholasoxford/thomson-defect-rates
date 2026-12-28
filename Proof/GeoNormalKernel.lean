module

public import GeoFaceAE
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! # Tangent jets of radial normalization -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace

variable {p v w : Point}

theorem inv_radius (hp : 0 < ‖p‖) :
    HasFDerivAt (fun q : Point => ‖q‖⁻¹) ((-(‖p‖⁻¹)^3) • innerSL ℝ p) p := by
  have d := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sqrt (pow_ne_zero 2 hp.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at d
  apply ((hasDerivAt_inv hp.ne').comp_hasFDerivAt p d).congr_fderiv
  ext x
  simp only [smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp

theorem normal_smooth (hp : 0 < ‖p‖) : ContDiffAt ℝ 2 normalizeRay p :=
  ((contDiffAt_id.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul contDiffAt_id

theorem normal_first (hp : 0 < ‖p‖) (v : Point) :
    fderiv ℝ normalizeRay p v =
      ‖p‖⁻¹ • v + (-(‖p‖⁻¹)^3 * ⟪p,v⟫) • p := by
  have h := (inv_radius hp).smul (hasFDerivAt_id (𝕜 := ℝ) p)
  exact congrArg (fun L : Point →L[ℝ] Point => L v) h.fderiv

theorem normal_tangent (hp : ‖p‖ = 1) (hv : ⟪p,v⟫ = 0) :
    fderiv ℝ normalizeRay p v = v := by
  rw [normal_first (show 0 < ‖p‖ by rw [hp]; exact zero_lt_one),hp,hv]
  simp

theorem eval_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Point → E}
    (h : ContDiffAt ℝ 2 F p) (v w : Point) :
    fderiv ℝ (fun q => fderiv ℝ F q v) p w =
      fderiv ℝ (fderiv ℝ F) p w v := by
  have t := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  rw [fderiv_clm_apply t (differentiableAt_const v)]
  simp


theorem normal_second (hp : ‖p‖ = 1) (hv : ⟪p,v⟫ = 0) (hw : ⟪p,w⟫ = 0) :
    fderiv ℝ (fderiv ℝ normalizeRay) p w v = (-⟪w,v⟫) • p := by
  have pos : 0 < ‖p‖ := by rw [hp]; exact zero_lt_one
  have eq : (fun q => fderiv ℝ normalizeRay q v) =ᶠ[𝓝 p]
      fun q => ‖q‖⁻¹ • v + (-(‖q‖⁻¹)^3 * ⟪q,v⟫) • q := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds pos)] with q hq
    exact normal_first hq v
  have di := inv_radius pos
  have lin : HasFDerivAt (fun q : Point => ⟪q,v⟫) (innerSL ℝ v) p := by
    rw [show (fun q : Point => ⟪q,v⟫) = (innerSL ℝ v : Point → ℝ) from
      funext fun q => real_inner_comm v q]
    exact (innerSL ℝ v).hasFDerivAt
  have d := (di.smul_const v).add ((((di.pow 3).neg).mul lin).smul
    (hasFDerivAt_id (𝕜 := ℝ) p))
  rw [← eval_second (normal_smooth pos) v w,
    (d.congr_of_eventuallyEq eq).fderiv]
  simp [hp,hv,hw,real_inner_comm w v]
end Thomson.DyadicGeo.SourceKernel

