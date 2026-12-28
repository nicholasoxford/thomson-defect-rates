module

public import GeoLatitudeFrame
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Moving frame along a latitude

In the coordinates used for the latitude circles, colat points toward
increasing colatitude and east toward increasing longitude. The normal
component of the east derivative is retained in the ambient space.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real Spherical Spherical.Zonal RoundCenter

def colat (z : Center) (θ t : ℝ) : Point :=
  (latitudeAxis z).symm !₂[-sin θ, cos θ*cos t, cos θ*sin t]

def east (z : Center) (t : ℝ) : Point :=
  (latitudeAxis z).symm !₂[0, -sin t, cos t]

theorem latitude_cos_val (z : Center) {θ : ℝ} (hθ : 0 < sin θ) (t : ℝ) :
    (latitude z (cos θ) t).val =
      (latitudeAxis z).symm !₂[cos θ, sin θ*cos t, sin θ*sin t] := by
  have clamp := latClamp_eq (h := cos θ) ⟨neg_one_le_cos θ,cos_le_one θ⟩
  change (latitudeAxis z).symm (act (spin 1 t) (meridian (cos θ))).val = _
  rw [turn_meridian,latRadius,clamp, ← abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_pos hθ]

private theorem frame_deriv (z : Center) {u v w : ℝ → ℝ} {a b c t : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) (hw : HasDerivAt w c t) :
    HasDerivAt (fun s => (latitudeAxis z).symm !₂[u s,v s,w s])
      ((latitudeAxis z).symm !₂[a,b,c]) t := by
  have d : HasDerivAt (fun s => ![u s,v s,w s]) ![a,b,c] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.trans
    (latitudeAxis z).symm.toContinuousLinearEquiv
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d

private theorem parallel_deriv (z : Center) (a b t : ℝ) :
    HasDerivAt (fun s => (latitudeAxis z).symm !₂[a,b*cos s,b*sin s])
      (b • east z t) t := by
  refine (frame_deriv z (hasDerivAt_const t a) ((hasDerivAt_cos t).const_mul b)
    ((hasDerivAt_sin t).const_mul b)).congr_deriv ?_
  rw [east, ← map_smul]
  apply congrArg (latitudeAxis z).symm
  ext i
  fin_cases i
  · exact (mul_zero b).symm
  · rfl
  · rfl

theorem latitude_deriv (z : Center) {θ : ℝ} (hθ : 0 < sin θ) (t : ℝ) :
    HasDerivAt (fun s => (latitude z (cos θ) s).val) (sin θ • east z t) t := by
  simp_rw [latitude_cos_val z hθ]
  exact parallel_deriv z (cos θ) (sin θ) t

theorem colat_deriv (z : Center) (θ t : ℝ) :
    HasDerivAt (colat z θ) (cos θ • east z t) t :=
  parallel_deriv z (-sin θ) (cos θ) t

theorem east_deriv (z : Center) {θ : ℝ} (hθ : 0 < sin θ) (t : ℝ) :
    HasDerivAt (east z) ((-cos θ) • colat z θ t - sin θ • (latitude z (cos θ) t).val) t := by
  refine (frame_deriv z (hasDerivAt_const t (0:ℝ))
    (hasDerivAt_sin t).neg (hasDerivAt_cos t)).congr_deriv ?_
  rw [colat,latitude_cos_val z hθ, ← map_smul, ← map_smul, ← map_sub]
  apply congrArg (latitudeAxis z).symm
  ext i
  fin_cases i
  · change (0:ℝ) = -cos θ * -sin θ - sin θ * cos θ
    ring
  · change -cos t = -cos θ * (cos θ*cos t) - sin θ * (sin θ*cos t)
    linear_combination cos t * cos_sq_add_sin_sq θ
  · change -sin t = -cos θ * (cos θ*sin t) - sin θ * (sin θ*sin t)
    linear_combination sin t * cos_sq_add_sin_sq θ

theorem latitude_colat_axis (z : Center) {θ : ℝ} (hθ : 0 < sin θ) (t : ℝ) :
    cos θ • (latitude z (cos θ) t).val - sin θ • colat z θ t = z.val := by
  apply (latitudeAxis z).injective
  rw [colat,latitude_cos_val z hθ, map_sub, map_smul, map_smul,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    latitudeAxis_map]
  ext i
  fin_cases i
  · change cos θ*cos θ - sin θ * -sin θ = (axis 0) 0
    simpa [axis,sq] using cos_sq_add_sin_sq θ
  · change cos θ*(sin θ*cos t) - sin θ*(cos θ*cos t) = (axis 0) 1
    simp [axis]
    ring
  · change cos θ*(sin θ*sin t) - sin θ*(cos θ*sin t) = (axis 0) 2
    simp [axis]
    ring

end Thomson.DyadicGeo
