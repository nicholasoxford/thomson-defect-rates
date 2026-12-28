module

public import GeoPolarAxisDerivative
public import GeoStretchSizes
public import GeoStretchRaw
public import GeoFrameTensor
public import GeoFrameParallel
public import GeoPositiveCharts

@[expose] public section

/-!
# The actual polar stretch realizes the rotation law

An ambient matrix field defined by the pullback metric can be used in
every positively oriented tangent frame. This proof differentiates only
along one rotation at a time, so no global choice of moving frames is used.
-/
noncomputable section
namespace Thomson.DyadicGeo.Frame
open Spherical RoundCenter Filter Topology
open scoped RealInnerProductSpace

variable {T : AngularTensor} {p : Center} {Y : Development} {x y : Point}

theorem models (near : ∀ a, T a =ᶠ[𝓝 p] fun q => raw Y a q.val)
    (germs : ∀ᶠ q : Center in 𝓝 p, MapGerm Y q.val)
    (h : TangentBasis p x y) (o : orientation Y p.val x y) :
    ∃ sign : ℝ, ShellField.Models T p (h.axes sign) (germs.self_of_nhds.jet o) := by
  obtain ⟨sign,path⟩ := h.parallel
  have g := germs.self_of_nhds
  refine ⟨sign,fun a => (near a).eq_of_nhds.trans (raw_tensor h g o sign a),?_⟩
  intro a b
  obtain ⟨X,V,ex,ev,hf,dx,dv,d⟩ := path b
  let x' (k : Fin 3) (r : ℝ) := -⟪V r,generator k (spin b r p.val)⟫
  let y' (k : Fin 3) (r : ℝ) := ⟪X r,generator k (spin b r p.val)⟫
  have tx (k) : x' k 0 = (h.axes sign).x k := by
    unfold x'
    rw [spin_zero_vec,ev]
    rfl
  have ty (k) : y' k 0 = (h.axes sign).y k := by
    unfold y'
    rw [spin_zero_vec,ex]
    rfl
  have c := column_path g h o sign b ex ev dx dv
  have u := c.entry_derivative (i := a) tx ty (fun k => (d k).1) (fun k => (d k).2)
  apply HasDerivAt.deriv
  apply u.congr_of_eventuallyEq
  filter_upwards [(near (a,b)).comp_tendsto (spin_tendsto b p),
    (spin_tendsto b p).eventually germs,hf,c.positive] with r e gr hr pos
  have q : orientation Y (act (spin b r) p).val (X r) (V r) := pos
  exact e.trans (raw_tensor hr gr q sign (a,b))

theorem oriented_basis {r B : ℝ} (m : LocalMetric Y p r B)
    (hr : 0 ≤ r) (small : B ≤ 1/4) :
    ∃ x y, TangentBasis p x y ∧ orientation Y p.val x y := by
  obtain ⟨F⟩ := Gnomonic.exists_frame p
  have h := F.basis
  rcases lt_or_gt_of_ne (m.jac_nonzero hr small h) with neg|pos
  · refine ⟨F.f,F.e,⟨h.yy,h.xx,(real_inner_comm _ _).trans h.yx,h.yp,h.xp⟩,?_⟩
    have e : signedJac Y p.val F.f F.e = -signedJac Y p.val F.e F.f := by
      simp only [signedJac,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      ring
    exact (neg_pos.mpr neg).trans_eq e.symm
  · exact ⟨F.e,F.f,h,pos⟩

theorem scaled {r B : ℝ} (near : ∀ a, T a =ᶠ[𝓝 p] fun q => raw Y a q.val)
    (germs : ∀ᶠ q : Center in 𝓝 p, MapGerm Y q.val)
    (c : ContDiffAt ℝ 3 Y p.val) (m : LocalMetric Y p r B)
    (hr : 0 ≤ r) (small : B ≤ 1/4) : ShellField.Scaled T p r B := by
  obtain ⟨x,y,h,o⟩ := oriented_basis m hr small
  obtain ⟨sign,mod⟩ := models near germs h o
  refine ⟨?_,Or.inr ⟨h.axes sign,m.1.jet o,mod,m.polar_control hr small h o⟩⟩
  intro a
  exact ⟨raw Y a,raw_two c (trace_pos h m.1 o) (det_pos h m.1 o) a,near a⟩

end Thomson.DyadicGeo.Frame
