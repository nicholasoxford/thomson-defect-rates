module

public import GeoFrameTransport

@[expose] public section

/-! # Derivatives of the projected rotation axes in a parallel frame -/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Topology Spherical Spherical.Zonal RoundCenter
open scoped RealInnerProductSpace

theorem generator_deriv {u : ℝ → Point} {v : Point} (du : HasDerivAt u v 0)
    (a : Fin 3) : HasDerivAt (fun t => generator a (u t)) (generator a v) 0 := by
  have h (i : Fin 3) : HasDerivAt (fun t => u t i) (v i) 0 := by
    simpa only [axis_l,inner_zero_left,add_zero] using (hasDerivAt_const (0:ℝ) (axis i)).inner ℝ du
  simp_rw [generator_formula]
  exact ((h _).neg.smul_const _).add ((h _).smul_const _)

namespace TangentBasis

variable {p : Center} {x y : Point}

theorem projected_variation (h : TangentBasis p x y) (a b : Fin 3) :
    ⟪y,generator a (generator b p.val)⟫ = (h.axes h.sign).z a * (h.axes h.sign).y b ∧
    ⟪x,generator a (generator b p.val)⟫ = (h.axes h.sign).z a * (h.axes h.sign).x b := by
  rw [generator_skew a y,generator_skew a x,h.generator_eq h.sign b,inner_sub_left,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,generator_perp,generator_perp,generator_skew a x y,
    h.normal_component]
  constructor <;> ring

theorem parallel (h : TangentBasis p x y) :
    ∃ sign : ℝ, ∀ b : Fin 3, ∃ X Y : ℝ → Point, X 0 = x ∧ Y 0 = y ∧
    (∀ᶠ r in 𝓝 0, TangentBasis (act (spin b r) p) (X r) (Y r)) ∧
    HasDerivAt X (-(h.axes sign).y b • p.val) 0 ∧
    HasDerivAt Y ((h.axes sign).x b • p.val) 0 ∧
    ∀ a, HasDerivAt (fun r => -⟪Y r,generator a (spin b r p.val)⟫)
      (-(h.axes sign).z a * (h.axes sign).y b) 0 ∧
    HasDerivAt (fun r => ⟪X r,generator a (spin b r p.val)⟫)
      ((h.axes sign).z a * (h.axes sign).x b) 0 := by
  refine ⟨h.sign,?_⟩
  intro b
  let X (r : ℝ) := Frame.carry p x (spin b r p.val)
  let Y (r : ℝ) := Frame.carry p y (spin b r p.val)
  have cx : X 0 = x := by unfold X; rw [spin_zero_vec,Frame.carry_self h.xp]
  have cy : Y 0 = y := by unfold Y; rw [spin_zero_vec,Frame.carry_self h.yp]

  have du := spin_hasDeriv b p.val
  have dx : HasDerivAt X (-(h.axes h.sign).y b • p.val) 0 :=
    Frame.carry_deriv (spin_zero_vec b p.val) du h.xp
  have dy : HasDerivAt Y ((h.axes h.sign).x b • p.val) 0 :=
    Frame.carry_deriv (spin_zero_vec b p.val) du h.yp
  have c : ContinuousAt (fun r => act (spin b r) p) 0 := by
    rw [ContinuousAt,spin_zero]
    exact spin_tendsto b p
  refine ⟨X,Y,cx,cy,Frame.carry_near (spin_zero b p) c h,dx,dy,?_⟩
  intro a
  have dg := generator_deriv du a
  obtain ⟨a₁,a₂⟩ := h.projected_variation a b
  constructor
  · refine (dy.inner ℝ dg).neg.congr_deriv ?_
    rw [cy,spin_zero_vec,real_inner_smul_left,generator_perp,mul_zero,add_zero,a₁,neg_mul]
  · refine (dx.inner ℝ dg).congr_deriv ?_
    rw [cx,spin_zero_vec,real_inner_smul_left,generator_perp,mul_zero,add_zero,a₂]

end TangentBasis
end Thomson.DyadicGeo
