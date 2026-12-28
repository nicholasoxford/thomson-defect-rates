module

public import Neighbors
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# One orientation for all six faces of a clean star

The difference of suitably rescaled adjacent support functionals vanishes
on the common spoke. The two remaining vertices have strictly opposite
signs under this functional. It follows that all six consecutive triples
have determinants of the same sign, regardless of the point at which
the azimuth ordering was cut.
-/
noncomputable section
namespace Thomson.DyadicGeo

private def axesBasis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def orientedVolume (v w z : Point) : ℝ := axesBasis.det ![v,w,z]

theorem orientedVolume_swap (v w z : Point) :
    orientedVolume w v z = -orientedVolume v w z := by
  have e : ![v,w,z] ∘ Equiv.swap (0 : Fin 3) 1 = ![w,v,z] := by
    funext a
    fin_cases a <;> rfl
  unfold orientedVolume
  rw [← e,AlternatingMap.map_swap _ _ (by decide : (0 : Fin 3) ≠ 1)]

theorem orientedVolume_last (v w z : Point) :
    orientedVolume v z w = -orientedVolume v w z := by
  have e : ![v,w,z] ∘ Equiv.swap (1 : Fin 3) 2 = ![v,z,w] := by
    funext a
    fin_cases a <;> rfl
  unfold orientedVolume
  rw [← e,AlternatingMap.map_swap _ _ (by decide : (1 : Fin 3) ≠ 2)]

private theorem volume_expand (v w z : Point) (a b d : ℝ) :
    orientedVolume v z (a • v + b • w + d • z) = -b * orientedVolume v w z := by
  have e (p : Point) : Function.update ![v,z,w] 2 p = ![v,z,p] := by
    funext i
    fin_cases i <;> rfl
  have zero₀ : axesBasis.det ![v,z,v] = 0 :=
    axesBasis.det.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have zero₁ : axesBasis.det ![v,z,z] = 0 :=
    axesBasis.det.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  have last := orientedVolume_last v w z
  unfold orientedVolume at last ⊢
  rw [← e,AlternatingMap.map_update_add,AlternatingMap.map_update_add,
    AlternatingMap.map_update_smul,AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul,e,e,e,zero₀,zero₁,last]
  simp only [smul_eq_mul]
  ring

theorem volume_nonzero {v w z : Point} (li : LinearIndependent ℝ ![v,w,z]) :
    orientedVolume v w z ≠ 0 := by
  have full := li.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  exact (axesBasis.is_basis_iff_det.mp ⟨li,full⟩).ne_zero

/-- The linear functional u separates the two third vertices w and q
across the common spoke (v,z). -/
theorem volume_same_side {v w z q u : Point} (li : LinearIndependent ℝ ![v,w,z])
    (hv : inner ℝ u v = 0) (hz : inner ℝ u z = 0)
    (hw : 0 < inner ℝ u w) (hq : inner ℝ u q < 0) :
    0 < orientedVolume v w z ↔ 0 < orientedVolume v z q := by
  have full := li.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have mem : q ∈ Submodule.span ℝ (Set.range ![v,w,z]) := by rw [full]; trivial
  obtain ⟨f,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  rw [Fin.sum_univ_three] at e
  change f 0 • v + f 1 • w + f 2 • z = q at e
  rw [← e,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,hv,hz,mul_zero,mul_zero,zero_add,add_zero] at hq
  have neg : 0 < -f 1 := neg_pos.mpr (neg_of_mul_neg_left hq hw.le)
  rw [← e,volume_expand,mul_pos_iff_of_pos_left neg]

end Thomson.DyadicGeo

namespace Thomson.FineStar.Cycle
open DyadicGeo

variable {n : ℕ} {x : Config n} {i : Fin n} {η : ℝ}
    {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ} (c : Cycle x η i y φ)

include c in
theorem triple_independent (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) (a : Fin 6) :
    LinearIndependent ℝ ![x i,x (y a),x (y (a+1))] := by
  obtain ⟨_,_,_,u,t,_,pos,hi,hj,hk,_⟩ := c.caps a
  have ind := (c.exposed unit tol a).1
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro f he
  rw [Fin.sum_univ_three] at he
  change f 0 • x i + f 1 • x (y a) + f 2 • x (y (a+1)) = 0 at he
  have sum : f 0 + f 1 + f 2 = 0 := by
    have dot := congrArg (fun p => inner ℝ u p) he
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,hi,hj,hk,
      ← add_mul] at dot
    exact (mul_eq_zero.mp dot).resolve_right pos.ne'
  have base : f 0 • x i + f 1 • x i + f 2 • x i = 0 := by
    rw [← add_smul,← add_smul,sum,zero_smul]
  have eq : f 1 • (x (y a)-x i) + f 2 • (x (y (a+1))-x i) = 0 := by
    rw [smul_sub,smul_sub]
    convert sub_eq_zero.mpr (he.trans base.symm) using 1
    abel
  have coeff := ind ![f 1,f 2] (by rw [Fin.sum_univ_two]; exact eq)
  have one : f 1 = 0 := coeff 0
  have two : f 2 = 0 := coeff 1
  intro b
  fin_cases b
  · change f 0 = 0
    linarith only [one,two,sum]
  · exact one
  · exact two

include c in
private theorem step (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) (a : Fin 6) :
    0 < orientedVolume (x i) (x (y a)) (x (y (a+1))) ↔
      0 < orientedVolume (x i) (x (y (a+1))) (x (y (a+1+1))) := by
  obtain ⟨_,_,_,u,t,_,ht,hi,hj,hk,below⟩ := c.caps a
  obtain ⟨_,_,_,v,s,_,hs,gi,gk,gl,lower⟩ := c.caps (a+1)
  have gj := lower (y a) (c.star.other a) (c.star.inj.ne (by fin_cases a <;> decide))
    (c.star.inj.ne (by fin_cases a <;> decide))
  have hl := below (y (a+1+1)) (c.star.other _) (c.star.inj.ne (by fin_cases a <;> decide))
    (c.star.inj.ne (by fin_cases a <;> decide))
  apply volume_same_side (u := s • u - t • v) (c.triple_independent unit tol a)
  · rw [inner_sub_left, real_inner_smul_left,real_inner_smul_left,hi,gi]
    ring
  · rw [inner_sub_left, real_inner_smul_left,real_inner_smul_left,hk,gk]
    ring
  · rw [inner_sub_left, real_inner_smul_left,real_inner_smul_left,hj]
    linarith only [mul_lt_mul_of_pos_left gj ht]
  · rw [inner_sub_left, real_inner_smul_left,real_inner_smul_left,gl]
    linarith only [mul_lt_mul_of_pos_left hl hs]

def forward (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) :=
  0 < orientedVolume (x i) (x (y 0)) (x (y 1))

include c in
theorem forward_iff (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) (a : Fin 6) :
    forward x i y ↔ 0 < orientedVolume (x i) (x (y a)) (x (y (a+1))) := by
  have h := c.step unit tol
  fin_cases a
  · rfl
  · exact h 0
  · exact (h 0).trans (h 1)
  · exact ((h 0).trans (h 1)).trans (h 2)
  · exact (h 5).symm.trans (h 4).symm
  · exact (h 5).symm

end Thomson.FineStar.Cycle
