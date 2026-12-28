module

public import GeoGnomonic
public import GeoSpinExtension

@[expose] public section

/-! # Components and orientation of the three rotation axes in a tangent frame -/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical Spherical.Zonal RoundCenter
open scoped RealInnerProductSpace

theorem generator_skew (a : Fin 3) (x y : Point) :
    ⟪x,generator a y⟫ = -⟪y,generator a x⟫ := by
  simp only [generator_inner]
  fin_cases a <;> simp <;> ring

namespace TangentBasis

variable {p : Center} {x y : Point}

theorem expand (h : TangentBasis p x y) (v : Point) :
    v = ⟪p.val,v⟫ • p.val + (⟪x,v⟫ • x + ⟪y,v⟫ • y) := by
  have li := Gnomonic.independent h
  have span := li.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have mem : v ∈ Submodule.span ℝ (Set.range ![p.val,x,y]) := by rw [span]; trivial
  obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  rw [Fin.sum_univ_three] at e
  change a 0 • p.val + a 1 • x + a 2 • y = v at e
  have pp : ⟪p.val,p.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,p.property,one_pow]
  have px : ⟪p.val,x⟫ = 0 := (real_inner_comm _ _).trans h.xp
  have py : ⟪p.val,y⟫ = 0 := (real_inner_comm _ _).trans h.yp
  have xy : ⟪x,y⟫ = 0 := (real_inner_comm _ _).trans h.yx
  rw [← e]
  simp only [inner_add_right,real_inner_smul_right,pp,px,py,xy,h.xp,h.yp,
    h.xx,h.yy,h.yx,mul_zero,mul_one,add_zero,zero_add,add_assoc]

theorem generator_eq (h : TangentBasis p x y) (sign : ℝ) (a : Fin 3) :
    generator a p.val = (h.axes sign).y a • x - (h.axes sign).x a • y := by
  have e := h.expand (generator a p.val)
  rw [generator_perp,zero_smul,zero_add] at e
  simpa only [axes,neg_smul,sub_neg_eq_add] using e

/-- The oriented unit normal, in the original coordinate order. -/
def normal (x y : Point) : Point :=
  !₂[⟪y,generator 1 x⟫,⟪y,generator 2 x⟫,⟪y,generator 0 x⟫]

def sign (_h : TangentBasis p x y) := ⟪p.val,normal x y⟫

theorem normal_eq (h : TangentBasis p x y) : normal x y = h.sign • p.val := by
  have px : ⟪x,normal x y⟫ = 0 := by
    simp only [normal,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
    simp [generator]
    ring
  have py : ⟪y,normal x y⟫ = 0 := by
    simp only [normal,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
    simp [generator]
    ring
  have e := h.expand (normal x y)
  rw [px,py,zero_smul,zero_smul,add_zero,add_zero] at e
  exact e

theorem sign_sq (h : TangentBasis p x y) : h.sign ^ 2 = 1 := by
  have e : ⟪normal x y,normal x y⟫ = 1 := by
    have g := generator_sum x y y
    rw [h.xx,h.yy,h.yx,Fin.sum_univ_three] at g
    simp only [normal,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
    simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three] at g
    exact (by convert g using 1 <;> simp; ring)
  rw [h.normal_eq,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    p.property,one_pow,mul_one] at e
  exact (pow_two _).trans e

theorem normal_component (h : TangentBasis p x y) (a : Fin 3) :
    ⟪y,generator a x⟫ = (h.axes h.sign).z a := by
  have e (i : Fin 3) : (normal x y) i = h.sign * p.val i := by
    rw [h.normal_eq]; rfl
  fin_cases a
  · exact e 2
  · exact e 0
  · exact e 1

end TangentBasis
end Thomson.DyadicGeo
