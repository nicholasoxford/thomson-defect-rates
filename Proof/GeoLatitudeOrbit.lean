module

public import GeoLatitudeFrame
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! # Every point lies on its latitude orbit -/
noncomputable section
namespace Thomson.DyadicGeo
open Real Set Spherical Spherical.Zonal RoundCenter MeasureTheory
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem latitude_exists (z p : Center) : ∃ s : ℝ, latitude z (height z p) s = p := by
  let v := (act (latitudeAxis z) p).val
  let u : ℂ := ⟨v 1,v 2⟩
  have unit : ‖v‖ = 1 := (act (latitudeAxis z) p).property
  have he : latClamp (height z p) = v 0 :=
    (latClamp_eq (height_bounds z p)).trans (latitudeAxis_height z p).symm
  have r : latRadius (height z p) = ‖u‖ := by
    apply (sq_eq_sq₀ (show 0 ≤ latRadius (height z p) from Real.sqrt_nonneg _) (norm_nonneg u)).mp
    rw [latRadius_sq,he,Complex.sq_norm,Complex.normSq_apply]
    have h : ‖v‖^2 = 1 := by rw [unit,one_pow]
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs,sq_abs] at h
    change 1 - v 0^2 = v 1 * v 1 + v 2 * v 2
    linarith only [h]
  refine ⟨u.arg,Subtype.ext ((latitudeAxis z).injective ?_)⟩
  change (act (latitudeAxis z) (latitude z (height z p) u.arg)).val = v
  rw [latitude_coordinates,he,r,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  ext i
  fin_cases i <;> rfl

/-- Conjugate the rotation of the last two coordinates into the frame at z. -/
def latitudeSpin (z : Center) (s : ℝ) : Point ≃ₗᵢ[ℝ] Point :=
  ((latitudeAxis z).trans (spin 1 s)).trans (latitudeAxis z).symm

theorem latitudeSpin_cont (z : Center) :
    Continuous (fun w : ℝ × Center => act (latitudeSpin z w.1) w.2) := by
  have c : Continuous (fun w : ℝ × Center => (w.1,act (latitudeAxis z) w.2)) :=
    continuous_fst.prodMk ((latitude_act_cont (latitudeAxis z)).comp continuous_snd)
  have h := (latitude_act_cont (latitudeAxis z).symm).comp (turn_cont.comp c)
  simp only [Function.comp_def] at h
  exact h

theorem latitudeSpin_shift (z : Center) (s h t : ℝ) :
    act (latitudeSpin z s) (latitude z h t) = latitude z h (s + t) := by
  have inv (p : Center) : act (latitudeAxis z) (act (latitudeAxis z).symm p) = p :=
    Subtype.ext ((latitudeAxis z).apply_symm_apply p.val)
  change act (latitudeAxis z).symm (act (spin 1 s)
    (act (latitudeAxis z) (act (latitudeAxis z).symm (act (spin 1 t) (meridian h))))) = _
  rw [inv,← spin_add]
  rfl

theorem latitudeSpin_preserving (z : Center) (s : ℝ) :
    MeasurePreserving (act (latitudeSpin z s)) round round := invariant _

end Thomson.DyadicGeo
