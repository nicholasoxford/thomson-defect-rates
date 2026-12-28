module

public import GeoStarCocycle
public import Mathlib.Topology.LocallyFinite

@[expose] public section

/-!
# Linear-fractional face formulas and continuity

Each sector is a closed spherical triangle cut out by three homogeneous
linear inequalities. On that sector the chart is the quotient of a linear
combination of three fixed complex labels by a positive linear form.
The resulting formulas also apply at a spoke and at the center.
-/
noncomputable section
namespace Thomson.FineStar.Cycle
open DyadicGeo

abbrev FaceCoordinates := Fin 3 → Point →ₗ[ℝ] ℝ

def faceCone (L : FaceCoordinates) : Set Point :=
  {p | ‖p‖ = 1 ∧ 0 ≤ L 0 p ∧ 0 ≤ L 1 p ∧ 0 ≤ L 2 p}

def faceDenom (L : FaceCoordinates) (p : Point) := L 0 p + L 1 p + L 2 p

theorem faceCone_closed (L : FaceCoordinates) : IsClosed (faceCone L) :=
  (isClosed_eq continuous_norm continuous_const).inter <|
    (isClosed_le continuous_const (L 0).continuous_of_finiteDimensional).inter <|
    (isClosed_le continuous_const (L 1).continuous_of_finiteDimensional).inter
    (isClosed_le continuous_const (L 2).continuous_of_finiteDimensional)

variable {n : ℕ} {x : Config n} {i j k : Fin n}

private theorem face_coords (li : LinearIndependent ℝ ![x i,x j,x k]) :
    ∃ L : FaceCoordinates,
      (∀ p, p = L 0 p • x i + L 1 p • x j + L 2 p • x k) ∧
      ∀ p, ‖p‖ = 1 → RayBary x p i j k → p ∈ faceCone L := by
  have full := li.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  let B := Module.Basis.mk li full.ge
  have repr (p : Point) : p = B.coord 0 p • x i + B.coord 1 p • x j + B.coord 2 p • x k := by
    have h := B.sum_repr p
    rw [Fin.sum_univ_three] at h
    have base (a : Fin 3) : B a = ![x i,x j,x k] a := Module.Basis.mk_apply _ _ a
    rw [base,base,base] at h
    exact h.symm
  refine ⟨B.coord,repr,?_⟩
  intro p hp r
  have eq := (repr (r.scale • p)).symm.trans r.ray
  simp only [map_smul,smul_eq_mul] at eq
  let f : Fin 3 → ℝ := ![r.scale * B.coord 0 p - r.a, r.scale * B.coord 1 p - r.b,
    r.scale * B.coord 2 p - r.c]
  have zero : ∑ a, f a • ![x i,x j,x k] a = 0 := by
    rw [Fin.sum_univ_three]
    change (r.scale * B.coord 0 p - r.a) • x i + (r.scale * B.coord 1 p - r.b) • x j +
      (r.scale * B.coord 2 p - r.c) • x k = 0
    rw [sub_smul,sub_smul,sub_smul]
    convert sub_eq_zero.mpr eq using 1
    abel
  have all := Fintype.linearIndependent_iff.mp li f zero
  have ha : r.scale * B.coord 0 p = r.a := sub_eq_zero.mp (all 0)
  have hb : r.scale * B.coord 1 p = r.b := sub_eq_zero.mp (all 1)
  have hc : r.scale * B.coord 2 p = r.c := sub_eq_zero.mp (all 2)
  exact ⟨hp, nonneg_of_mul_nonneg_right (ha.symm ▸ r.a_nonneg) r.scale_pos,
    nonneg_of_mul_nonneg_right (hb.symm ▸ r.b_nonneg) r.scale_pos,
    nonneg_of_mul_nonneg_right (hc.symm ▸ r.c_nonneg) r.scale_pos⟩

variable {η : ℝ} {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}
    (c : Cycle x η i y φ) (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/100000)
    (small : spacing n ≤ 1/100)

include c unit tol small in
theorem chart_formula :
    ∃ L : Fin 6 → FaceCoordinates,
      (starBall x i ⊆ ⋃ a, faceCone (L a)) ∧
      ∀ a, ∀ p ∈ faceCone (L a), 0 < faceDenom (L a) p ∧
        chart x i y p = (faceDenom (L a) p)⁻¹ •
          (L a 1 p • label x i y (y a) + L a 2 p • label x i y (y (a+1))) := by
  have top : η ≤ 1/1000 := by linarith
  choose L repr inc using fun a => face_coords (c.triple_independent unit top a)
  refine ⟨L,?_,?_⟩
  · intro p hp
    obtain ⟨a,r,_⟩ := c.ball_cover unit tol small hp.1 hp.2.le
    exact Set.mem_iUnion.mpr ⟨a,inc a p hp.1 r⟩
  intro a p hp
  obtain ⟨one,ha,hb,hc⟩ := hp
  have pos : 0 < faceDenom (L a) p := by
    unfold faceDenom
    by_contra! low
    have e := repr a p
    rw [show L a 0 p = 0 by linarith only [ha,hb,hc,low],
      show L a 1 p = 0 by linarith only [ha,hb,hc,low],
      show L a 2 p = 0 by linarith only [ha,hb,hc,low],
      zero_smul,zero_smul,zero_smul,add_zero,add_zero] at e
    rw [e,norm_zero] at one
    exact zero_ne_one one
  let t := (faceDenom (L a) p)⁻¹
  have tp : 0 < t := inv_pos.mpr pos
  have total : t * L a 0 p + t * L a 1 p + t * L a 2 p = 1 := by
    rw [← mul_add,← mul_add]
    exact inv_mul_cancel₀ pos.ne'
  have eq : t • p = (t*L a 0 p) • x i + (t*L a 1 p) • x (y a) +
      (t*L a 2 p) • x (y (a+1)) := by
    simpa only [smul_add,smul_smul] using congrArg (fun q => t • q) (repr a p)
  let r : RayBary x p i (y a) (y (a+1)) :=
    ⟨t,_,_,_,tp,mul_nonneg tp.le ha,mul_nonneg tp.le hb,mul_nonneg tp.le hc,total,eq⟩
  refine ⟨pos,?_⟩
  rw [c.chart_eval unit top r,RayBary.eval,c.label_center,smul_zero,zero_add,
    smul_add,smul_smul,smul_smul]

include c unit tol small in
theorem chart_continuous : ContinuousOn (chart x i y) (starBall x i) := by
  obtain ⟨L,cover,form⟩ := c.chart_formula unit tol small
  refine ContinuousOn.mono ((locallyFinite_of_finite (fun a => faceCone (L a))).continuousOn_iUnion
    (fun a => faceCone_closed _) ?_) cover
  intro a
  have cont (b : Fin 3) := (L a b).continuous_of_finiteDimensional
  have den : Continuous (faceDenom (L a)) := ((cont 0).add (cont 1)).add (cont 2)
  have inv := den.continuousOn.inv₀ (s := faceCone (L a)) (fun p hp => (form a p hp).1.ne')
  have num : Continuous (fun p => L a 1 p • label x i y (y a) +
      L a 2 p • label x i y (y (a+1))) :=
    ((cont 1).smul continuous_const).add ((cont 2).smul continuous_const)
  exact (inv.smul num.continuousOn).congr (fun p hp => (form a p hp).2)

end Thomson.FineStar.Cycle
