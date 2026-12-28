module

public import GeoBasis
public import GeoDiskMoment
public import GeoVolumeCalc
public import GeoNormalKernel

@[expose] public section

/-!
# Oriented gnomonic coordinates about any point of the sphere

The same frame is used throughout a disk. Its choice need not vary
continuously with the pole. The coordinate plane carries the product
norm, while the quadratic form sq is the Euclidean squared length.
-/
noncomputable section
namespace Thomson.DyadicGeo
open DiskMoment Spherical Spherical.Zonal

structure Gnomonic (o : Center) where
  e : Point
  f : Point
  basis : TangentBasis o e f
  orient : 0 < orientedVolume o.val e f

namespace Gnomonic
variable {o : Center}

theorem independent {e f : Point} (B : TangentBasis o e f) :
    LinearIndependent ℝ ![o.val,e,f] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_three] at ha
  change a 0 • o.val + a 1 • e + a 2 • f = 0 at ha
  have pe : inner ℝ o.val e = 0 := (real_inner_comm _ _).trans B.xp
  have pf : inner ℝ o.val f = 0 := (real_inner_comm _ _).trans B.yp
  have ef : inner ℝ e f = 0 := (real_inner_comm _ _).trans B.yx
  have pp : inner ℝ o.val o.val = 1 := by rw [real_inner_self_eq_norm_sq,o.property,one_pow]
  have h (v : Point) := congrArg (fun q => inner ℝ v q) ha
  intro i
  fin_cases i
  · simpa only [inner_add_right,real_inner_smul_right,pe,pf,pp,inner_zero_right,mul_one,mul_zero,
      add_zero] using! h o.val
  · simpa only [inner_add_right,real_inner_smul_right,B.xp,B.xx,ef,inner_zero_right,mul_one,
      mul_zero,add_zero,zero_add] using! h e
  · simpa only [inner_add_right,real_inner_smul_right,B.yp,B.yy,B.yx,inner_zero_right,mul_one,
      mul_zero,zero_add] using! h f

theorem exists_frame (o : Center) : Nonempty (Gnomonic o) := by
  let e := (latitudeAxis o).symm (axis 1)
  let f := (latitudeAxis o).symm (axis 2)
  have B : TangentBasis o e f := by
    have fe : latitudeAxis o e = axis 1 := (latitudeAxis o).apply_symm_apply _
    have ff : latitudeAxis o f = axis 2 := (latitudeAxis o).apply_symm_apply _
    constructor <;> rw [← (latitudeAxis o).inner_map_map] <;>
      simp only [fe,ff,latitudeAxis_map,axis_l] <;> simp [axis]
  rcases lt_or_gt_of_ne (volume_nonzero (independent B)) with neg | pos
  · have swap : TangentBasis o f e :=
      ⟨B.yy,B.xx,(real_inner_comm _ _).trans B.yx,B.yp,B.xp⟩
    exact ⟨⟨f,e,swap,(orientedVolume_last _ _ _).symm ▸ neg_pos.mpr neg⟩⟩
  exact ⟨⟨e,f,B,pos⟩⟩

variable (F : Gnomonic o)

def lift : Plane →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight F.e +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight F.f

theorem lift_apply (x : Plane) : F.lift x = x.1 • F.e + x.2 • F.f := rfl

theorem lift_tangent (x : Plane) : inner ℝ o.val (F.lift x) = 0 := by
  rw [real_inner_comm,lift_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    F.basis.xp,F.basis.yp]
  ring

theorem lift_sq (x : Plane) : ‖F.lift x‖ ^ 2 = DiskMoment.sq x := by
  have ef : inner ℝ F.e F.f = 0 := (real_inner_comm _ _).trans F.basis.yx
  rw [← real_inner_self_eq_norm_sq,lift_apply]
  simp only [inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
    F.basis.xx,F.basis.yy,F.basis.yx,ef,DiskMoment.sq]
  ring

def affine (x : Plane) := o.val + F.lift x

theorem affine_sq (x : Plane) : ‖F.affine x‖^2 = 1 + DiskMoment.sq x := by
  rw [affine,norm_add_sq_real,F.lift_tangent,F.lift_sq,o.property]
  ring

theorem affine_ge (x : Plane) : 1 ≤ ‖F.affine x‖ := by
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [affine_sq,DiskMoment.sq]
  linarith only [sq_nonneg x.1,sq_nonneg x.2]

theorem affine_pos (x : Plane) : 0 < ‖F.affine x‖ := zero_lt_one.trans_le (F.affine_ge x)

def sky (x : Plane) : Center := ⟨normalizeRay (F.affine x),normalizeRay_unit (F.affine_pos x)⟩

theorem affine_sky (x : Plane) : ‖F.affine x‖ • (F.sky x).val = F.affine x := by
  change ‖F.affine x‖ • (‖F.affine x‖⁻¹ • F.affine x) = _
  rw [smul_smul,mul_inv_cancel₀ (F.affine_pos x).ne',one_smul]

theorem sky_height (x : Plane) : inner ℝ o.val (F.sky x).val = ‖F.affine x‖⁻¹ := by
  change inner ℝ o.val (‖F.affine x‖⁻¹ • F.affine x) = _
  rw [real_inner_smul_right,affine,inner_add_right,F.lift_tangent,real_inner_self_eq_norm_sq,
    o.property,one_pow,add_zero,mul_one]

theorem sky_near (x : Plane) : dist o.val (F.sky x).val ^ 2 ≤ DiskMoment.sq x := by
  rw [dist_eq_norm,norm_sub_sq_real,F.sky_height,o.property,(F.sky x).property]
  have pos := F.affine_pos x
  have a : 1 - ‖F.affine x‖⁻¹ ≤ ‖F.affine x‖ - 1 := by
    field_simp
    linarith only [sq_nonneg (‖F.affine x‖-1)]
  linarith only [a,F.affine_sq x,sq_nonneg (‖F.affine x‖-1)]

theorem sky_cont : Continuous F.sky := by
  have c : Continuous F.affine := continuous_const.add F.lift.continuous
  exact ((c.norm.inv₀ fun x => (F.affine_pos x).ne').smul c).subtype_mk _

end Gnomonic
end Thomson.DyadicGeo
