module

public import AtlasCylinderTile
public import CellCentered
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

/-! # Unit lattice area and the exact cell law -/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar MeasureTheory Real Set
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

def unitSquare : Set Vec := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
def reference (u : Vec) := latticeMap u - latticeMap (1/2,1/2)
def tile := reference '' unitSquare

theorem det_formula (f : Vec →L[ℝ] Vec) :
    f.det = (f (1,0)).1 * (f (0,1)).2 - (f (0,1)).1 * (f (1,0)).2 := by
  change LinearMap.det f.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one,Module.Basis.coe_finTwoProd_repr]
  rfl

def latticeD : Vec →L[ℝ] Vec :=
  { toFun := latticeMap
    map_add' := latticeMap_add
    map_smul' := by
      intro a u
      ext <;> simp [latticeMap] <;> ring
    cont := latticeMap_continuous }


theorem lattice_det : latticeD.det = 1 := by
  have h : (√(2/√3))^2 = 2/√3 := Real.sq_sqrt (by positivity)
  rw [det_formula]
  change (latticeMap (1,0)).1 * (latticeMap (0,1)).2 -
    (latticeMap (0,1)).1 * (latticeMap (1,0)).2 = 1
  calc
    _ = (√(2/√3))^2 * √3/2 := by simp only [latticeMap]; ring
    _ = 1 := by rw [h]; field_simp

theorem reference_deriv (u : Vec) : HasFDerivAt reference latticeD u :=
  (latticeD.hasFDerivAt (x := u)).sub_const (latticeMap (1/2,1/2))

theorem reference_inj : Function.Injective reference := by
  intro u v eq
  have e : latticeMap u = latticeMap v := sub_left_inj.mp eq
  have p : 0 < √(2/√3) := by positivity
  have snd : u.2 = v.2 := by
    have a := congrArg Prod.snd e
    change √(2/√3)*√3*u.2/2 = √(2/√3)*√3*v.2/2 at a
    exact mul_left_cancel₀ (by positivity : √(2/√3)*√3 ≠ 0)
      (by linarith only [a])
  have fst : u.1 = v.1 := by
    have a := congrArg Prod.fst e
    change √(2/√3)*(u.1+u.2/2) = √(2/√3)*(v.1+v.2/2) at a
    rw [snd] at a
    exact add_right_cancel (mul_left_cancel₀ p.ne' a)
  exact Prod.ext fst snd


theorem tile_compact : IsCompact tile :=
  (isCompact_Icc.prod isCompact_Icc).image
    (latticeMap_continuous.sub continuous_const)

theorem unit_law : centered = volume.restrict tile := by
  have eq : centered = (volume.restrict unitSquare).map reference := by
    have e : Ico (0:ℝ) 1 =ᵐ[volume] Icc (0:ℝ) 1 := Ico_ae_eq_Icc
    have mt : Measurable (fun x : Vec => x - latticeMap (1/2,1/2)) :=
      measurable_id.sub measurable_const
    have same : volume.restrict (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) = volume.restrict unitSquare :=
      Measure.restrict_congr_set (Measure.set_prod_ae_eq e e)
    rw [centered,para,Measure.map_map mt latticeMap_continuous.measurable,same]
    rfl
  have m : MeasurableSet unitSquare := measurableSet_Icc.prod measurableSet_Icc
  have change := map_withDensity_abs_det_fderiv_eq_addHaar volume m.nullMeasurableSet
    (f' := fun _ => latticeD) (fun x _ => (reference_deriv x).hasFDerivWithinAt)
    reference_inj.injOn
  rw [eq,tile,← change]
  simp only [lattice_det,abs_one,ENNReal.ofReal_one,withDensity_const,one_smul]

end Thomson.Competitor.Cylinder

