module

public import GeoNormalKernel
public import GeoRoundKernel
public import GeoMaps

@[expose] public section

/-!
# The second derivative has a normal correction

Use a fixed source while differentiating the average. Radial extension
gives the covariant Hessian when both arguments are tangent at the center.
-/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Filter Topology Spherical RoundCenter
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} {p v w : Point}

theorem radial_first (sf : ContDiff ℝ 2 F) (hp : ‖p‖ = 1) (hv : ⟪p,v⟫ = 0) :
    fderiv ℝ (F ∘ normalizeRay) p v = fderiv ℝ F p v := by
  have pos : 0 < ‖p‖ := by rw [hp]; exact zero_lt_one
  rw [fderiv_comp p (sf.differentiable (by norm_num) _)
      ((normal_smooth pos).differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply,normal_tangent hp hv, normalizeRay_self hp]

theorem radial_second (sf : ContDiff ℝ 2 F) (hp : ‖p‖ = 1)
    (hv : ⟪p,v⟫ = 0) (hw : ⟪p,w⟫ = 0) :
    fderiv ℝ (fderiv ℝ (F ∘ normalizeRay)) p w v =
      fderiv ℝ (fderiv ℝ F) p w v - ⟪w,v⟫ • fderiv ℝ F p p := by
  have pos : 0 < ‖p‖ := by rw [hp]; exact zero_lt_one
  have sn := normal_smooth pos
  have dn := sn.differentiableAt (by norm_num)
  have df := (sf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have eq : (fun x => fderiv ℝ (F ∘ normalizeRay) x v) =ᶠ[𝓝 p]
      fun x => (fderiv ℝ F ∘ normalizeRay) x (fderiv ℝ normalizeRay x v) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds pos)] with q hq
    rw [fderiv_comp q (sf.differentiable (by norm_num) _)
      ((normal_smooth hq).differentiableAt (by norm_num))]
    rfl

  have ev := ((sn.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const v)
  rw [← eval_second (sf.contDiffAt.comp p sn) v w, eq.fderiv_eq,
    fderiv_clm_apply ((df _).comp p dn) ev, fderiv_comp p (df _) dn]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,eval_second sn,normal_second hp hv hw,
    normal_tangent hp hv,normal_tangent hp hw,normalizeRay_self hp,map_neg,map_smul,neg_smul]
  rw [add_comm,sub_eq_add_neg]



theorem radial_germ {Y : Development} (sy : ContDiff ℝ 2 Y) (hp : ‖p‖ = 1) :
    MapGerm (Y ∘ normalizeRay) p := by
  have pos : 0 < ‖p‖ := by rw [hp]; exact zero_lt_one
  refine ⟨sy.contDiffAt.comp p (normal_smooth pos),?_⟩
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with s hs
  have hs' : 0 < s := hs
  simp only [Function.comp_apply,normalizeRay,norm_smul,hp,mul_one,Real.norm_of_nonneg hs'.le,
    smul_smul,inv_mul_cancel₀ hs'.ne',inv_one]

end Thomson.DyadicGeo.SourceKernel

