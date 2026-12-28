module

public import GeoMetricHessian
public import GeoChartMap

@[expose] public section

/-! # Reflection preserves the metric and reverses the oriented area -/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Topology Real Spherical RoundCenter SourceKernel DiskMoment
open scoped RealInnerProductSpace
variable {Y Z : Development} {p : Center} {a x y : Point}

def mirror (Y : Development) : Development := fun q => star (Y q)

theorem mirror_three (h : ContDiffAt ℝ 3 Y a) : ContDiffAt ℝ 3 (mirror Y) a :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp a h

theorem MapGerm.mirror_map (h : MapGerm Y a) : MapGerm (mirror Y) a := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp a h.smooth,?_⟩
  filter_upwards [h.radial] with s hs
  simp only [mirror,hs]

theorem mirror_first (h : DifferentiableAt ℝ Y a) (v : Point) :
    fderiv ℝ (mirror Y) a v = star (fderiv ℝ Y a v) := by
  let L := Complex.conjCLE.toContinuousLinearMap
  have e := (L.hasFDerivAt.comp a h.hasFDerivAt).fderiv
  change fderiv ℝ (L ∘ Y) a v = _
  rw [e]
  rfl

theorem MapGerm.mirror_second (h : MapGerm Y a) (w v : Point) :
    fderiv ℝ (fderiv ℝ (mirror Y)) a w v = star (fderiv ℝ (fderiv ℝ Y) a w v) := by
  let L := Complex.conjCLE.toContinuousLinearMap
  have e : (fun b => fderiv ℝ (mirror Y) b v) =ᶠ[𝓝 a]
      L ∘ fun b => fderiv ℝ Y b v := by
    filter_upwards [h.smooth.eventually (by norm_num)] with b hb
    exact mirror_first (hb.differentiableAt (by norm_num)) v
  have t := h.second.differentiableAt.clm_apply (differentiableAt_const v)
  rw [← eval_second h.mirror_map.smooth, e.fderiv_eq, fderiv_comp a L.differentiableAt t,
    ContinuousLinearMap.comp_apply, eval_second h.smooth,L.fderiv]
  rfl


theorem mirror_dot (u v : ℂ) : dot (vec (star u)) (vec (star v)) = dot (vec u) (vec v) := by
  simp only [dot,vec,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul_neg]

theorem mirror_coeff (h : DifferentiableAt ℝ Y a) (u v : Point) :
    coeff (mirror Y) a u v = coeff Y a u v := by
  rw [coeff,mirror_first h,mirror_first h,mirror_dot]
  rfl

theorem MapGerm.mirror_change (h : MapGerm Y a) (u v w : Point) :
    change (mirror Y) a u v w = change Y a u v w := by
  simp only [change,h.mirror_second,mirror_first h.first.differentiableAt,mirror_dot]

theorem LocalMetric.mirror_map {r B : ℝ} (h : LocalMetric Y p r B) :
    LocalMetric (mirror Y) p r B := by
  refine ⟨h.1.mirror_map,?_⟩
  intro u v w hu hv hw nu nv nw
  rw [mirror_coeff h.1.first.differentiableAt,h.1.mirror_change]
  exact h.2 u v w hu hv hw nu nv nw

end Thomson.DyadicGeo

