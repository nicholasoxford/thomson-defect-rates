module

public import GeoRotations
public import HeightLaw

@[expose] public section

/-!
# Latitude circles on the unit sphere

For each axis, choose one orthogonal map taking that axis to the
first coordinate vector. The longitude angle then runs through the
rotation in the last two coordinates. Clamping the height makes the
construction continuous also at and beyond the poles.
-/

noncomputable section
namespace Thomson.DyadicGeo
open Real Set Spherical Spherical.Zonal RoundCenter

def latClamp (h : ℝ) := max (-1) (min h 1)

theorem latClamp_mem (h : ℝ) : latClamp h ∈ Icc (-1:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem latClamp_eq {h : ℝ} (hh : h ∈ Icc (-1:ℝ) 1) : latClamp h = h := by
  rw [latClamp,min_eq_left hh.2,max_eq_right hh.1]

def latRadius (h : ℝ) := √(1 - latClamp h ^ 2)

theorem latRadius_sq (h : ℝ) : latRadius h ^ 2 = 1 - latClamp h ^ 2 := by
  obtain ⟨lo,hi⟩ := latClamp_mem h
  exact Real.sq_sqrt (by nlinarith only [lo,hi])

def meridian (h : ℝ) : Center :=
  ⟨!₂[latClamp h,latRadius h,0], by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    change ‖latClamp h‖^2 + ‖latRadius h‖^2 + ‖(0:ℝ)‖^2 = _
    simp [Real.norm_eq_abs,sq_abs,latRadius_sq]⟩

theorem meridian_cont : Continuous meridian := by
  have c : Continuous latClamp := by unfold latClamp; fun_prop
  have r : Continuous latRadius := (continuous_const.sub (c.pow 2)).sqrt
  have v : Continuous (fun h => (!₂[latClamp h,latRadius h,0] : Point)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (f := fun h : ℝ => ![latClamp h,latRadius h,0]) ?_
    apply continuous_pi
    intro i
    fin_cases i
    · exact c
    · exact r
    · exact continuous_const
  exact v.subtype_mk _

/-- The first coordinate in this fixed frame is the height relative to z. -/
def latitudeAxis (z : Center) : Point ≃ₗᵢ[ℝ] Point :=
  (ℝ ∙ (z.val - axis 0))ᗮ.reflection

theorem latitudeAxis_map (z : Center) : latitudeAxis z z.val = axis 0 := by
  have h : ‖axis 0‖ = 1 := by
    change ‖PiLp.single 2 (0 : Fin 3) (1 : ℝ) (β := fun _ => ℝ)‖ = 1
    rw [PiLp.norm_single,norm_one]
  exact Submodule.reflection_sub (z.property.trans h.symm)

theorem latitudeAxis_height (z p : Center) :
    (act (latitudeAxis z) p).val 0 = height z p := by
  rw [height,← (latitudeAxis z).inner_map_map,latitudeAxis_map,axis_l]
  rfl

theorem latitude_act_cont (E : Point ≃ₗᵢ[ℝ] Point) : Continuous (act E) :=
  (E.continuous.comp continuous_subtype_val).subtype_mk _

theorem turn_cont : Continuous (fun w : ℝ × Center => act (spin 1 w.1) w.2) := by
  have c : Continuous (fun w : ℝ × Center => (act (spin 1 w.1) w.2).val) := by
    change Continuous (fun w : ℝ × Center =>
      (act (Zonal.R (a:=1) (b:=2) (by decide) w.1) w.2).val)
    simp_rw [val_rot]
    have a := (coord_cont 1).comp (continuous_snd (X := ℝ))
    have b := (coord_cont 2).comp (continuous_snd (X := ℝ))
    exact ((continuous_subtype_val.comp continuous_snd).add
      (((((Real.continuous_cos.comp continuous_fst).sub continuous_const).mul a).sub
        ((Real.continuous_sin.comp continuous_fst).mul b)).smul continuous_const)).add
      ((((Real.continuous_sin.comp continuous_fst).mul a).add
        (((Real.continuous_cos.comp continuous_fst).sub continuous_const).mul b)).smul continuous_const)
  exact c.subtype_mk _

theorem turn_periodic (p : Center) : Function.Periodic (fun s => act (spin 1 s) p) (2*π) := by
  intro s
  apply Subtype.ext
  change (act (Zonal.R (a:=1) (b:=2) (by decide) (s + 2*π)) p).val =
    (act (Zonal.R (a:=1) (b:=2) (by decide) s) p).val
  rw [val_rot,cos_add_two_pi,sin_add_two_pi,val_rot]

theorem turn_meridian (h s : ℝ) :
    (act (spin 1 s) (meridian h)).val = !₂[latClamp h,latRadius h*cos s,latRadius h*sin s] := by
  change (act (Zonal.R (a:=1) (b:=2) (by decide) s) (meridian h)).val = _
  have h0 : (meridian h).val 0 = latClamp h := rfl
  have h1 : (meridian h).val 1 = latRadius h := rfl
  have h2 : (meridian h).val 2 = 0 := rfl
  rw [val_rot,h1,h2]
  ext i
  fin_cases i
  · change ((_ : Point) 0) = latClamp h
    simp [PiLp.add_apply,PiLp.smul_apply,axis,h0]
  · change ((_ : Point) 1) = latRadius h*cos s
    simp [PiLp.add_apply,PiLp.smul_apply,axis,h1]
    ring
  · change ((_ : Point) 2) = latRadius h*sin s
    simp [PiLp.add_apply,PiLp.smul_apply,axis,h2]
    ring

def latitude (z : Center) (h s : ℝ) : Center :=
  act (latitudeAxis z).symm (act (spin 1 s) (meridian h))

theorem latitude_cont (z : Center) :
    Continuous (fun w : ℝ × ℝ => latitude z w.1 w.2) := by
  have c : Continuous (fun w : ℝ × ℝ => (w.2, meridian w.1)) :=
    continuous_snd.prodMk (meridian_cont.comp continuous_fst)
  have h := (latitude_act_cont (latitudeAxis z).symm).comp (turn_cont.comp c)
  simpa only [Function.comp_def,latitude] using h

theorem latitude_periodic (z : Center) (h : ℝ) : Function.Periodic (latitude z h) (2*π) :=
  fun s => congrArg (act (latitudeAxis z).symm) (turn_periodic (meridian h) s)

theorem latitude_coordinates (z : Center) (h s : ℝ) :
    (act (latitudeAxis z) (latitude z h s)).val =
      !₂[latClamp h,latRadius h*cos s,latRadius h*sin s] := by
  change latitudeAxis z ((latitudeAxis z).symm (act (spin 1 s) (meridian h)).val) = _
  rw [LinearIsometryEquiv.apply_symm_apply,turn_meridian]

theorem latitude_height_clamp (z : Center) (h s : ℝ) : height z (latitude z h s) = latClamp h := by
  rw [← latitudeAxis_height,latitude_coordinates]
  rfl

theorem latitude_height (z : Center) {h : ℝ} (hh : h ∈ Icc (-1:ℝ) 1) (s : ℝ) :
    height z (latitude z h s) = h := (latitude_height_clamp z h s).trans (latClamp_eq hh)

end Thomson.DyadicGeo
