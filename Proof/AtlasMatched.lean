module

public import AtlasComparison

@[expose] public section

/-! # Unrounded midpoint estimates at a common longitude and height -/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real
namespace Segment
variable {h r t : ℝ} (e : Segment h)

def compatible (p q : DyadicSquare) : Prop :=
  e.x₁ = p.x ∧ e.j.z = p.y ∧ arctan e.j.b = p.angle ∧
  e.x₂ = q.x ∧ e.k.z = q.y ∧ arctan e.k.b = q.angle

theorem compare (rp : 0 < r) (rs : r ≤ 1/10000) (size : r ≤ 42*t)
    (hu : |e.u₁| ≤ r) (hv : |e.y₁| ≤ r)
    (hu' : |e.u| ≤ r) (hv' : |e.v| ≤ r)
    (matchAngle : |(arctan e.j.b + e.j.z*(e.X-e.x₁)) -
      (arctan e.k.b + e.k.z*(e.X-e.x₂))| ≤ t^2/2) :
    |e.j.A e.u₁ e.y₁ - e.k.A e.u e.v| ≤ 10^12*t^2 ∧
    |e.j.B e.u₁ e.y₁ - e.k.B e.u e.v| ≤ 10^12*t^2 ∧
    |e.j.C e.u₁ e.y₁ - e.k.C e.u e.v| ≤ 10^12*t^2 := by
  obtain ⟨_,a,_,b,_⟩ := e.jrange.mixed_box (hu.trans rs) (hv.trans rs)
  obtain ⟨_,a',_,b',_⟩ := e.krange.mixed_box (hu'.trans rs) (hv'.trans rs)
  have ang := e.jrange.rotation hu hv rs e.solve.1
  have ang' := e.krange.rotation hu' hv' rs (show e.k.longitude e.x₂ e.u e.v = e.X from rfl)
  have diff : |arctan (e.j.B e.u₁ e.y₁) - arctan (e.k.B e.u e.v)| ≤
      2*10^6*r^2 + t^2/2 := by
    refine (abs_sub_le _ (arctan e.j.b + e.j.z*(e.X-e.x₁)) _).trans ?_
    refine (add_le_add ang (abs_sub_le _ (arctan e.k.b + e.k.z*(e.X-e.x₂)) _)).trans ?_
    rw [abs_sub_comm (arctan e.k.b + e.k.z*(e.X-e.x₂))]
    linarith only [matchAngle,ang']
  have d := (from_angle b' b).trans (mul_le_mul_of_nonneg_left diff (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨p,ee,ff⟩ := e.jrange.mixed_residuals hu hv rp rs
  obtain ⟨_,ee',ff'⟩ := e.krange.mixed_residuals hu' hv' rp rs
  have equal : e.k.P e.v = e.j.P e.y₁ := by simp [Jet.P,v,y₁]
  rw [equal] at ee' ff'
  obtain ⟨ac,cc⟩ := compare_partials p a a' b b' ee ee' ff ff' d
  have sq := pow_le_pow_left₀ rp.le size 2
  exact ⟨ac.trans (by linarith only [sq,sq_nonneg t]),
    d.trans (by linarith only [sq,sq_nonneg t]),
    cc.trans (by linarith only [sq,sq_nonneg t])⟩


private theorem mid {l r c s : ℝ} (a : |l-c| ≤ s/2) (b : |r-c| ≤ s/2) :
    |(l+r)/2-c| ≤ s/2 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

theorem dyadic {s : ℝ} (a : DyadicSquare) (p q : DyadicSquare.Path)
    (link : e.compatible (a.leaf p) (a.leaf q))
    (lp : (a.leaf p).side = s) (lq : (a.leaf q).side = s)
    (small : s ≤ 1/2000000) (mesh : h ≤ s^4)
    (left : e.left ∈ (a.leaf p).box ∩ (a.leaf q).box)
    (right : e.right ∈ (a.leaf p).box ∩ (a.leaf q).box) :
    |e.j.A e.u₁ e.y₁ - e.k.A e.u e.v| ≤ 10^12*a.side^2 ∧
    |e.j.B e.u₁ e.y₁ - e.k.B e.u e.v| ≤ 10^12*a.side^2 ∧
    |e.j.C e.u₁ e.y₁ - e.k.C e.u e.v| ≤ 10^12*a.side^2 := by
  have pos : 0 < s := lp ▸ (a.leaf p).pos
  have sm : 3*s/2 ≤ 1/1000000 := by linarith only [small]
  have delta : |e.X - (e.left.1+e.right.1)/2| ≤ s := by
    have sh : s^4 ≤ s*(1/2000000)^3 := by
      rw [show s^4 = s*s^3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le small _) pos.le
    linarith only [e.X_close,e.small,mesh,sh,pos]
  obtain ⟨x₁,z₁,b₁,x₂,z₂,b₂⟩ := link
  have l := left
  have u := right
  simp only [Set.mem_inter_iff, DyadicSquare.box,Set.mem_ofPred_eq,lp,lq] at l u
  have hx : |e.X-e.x₁| ≤ 3*s/2 := by
    rw [x₁]
    refine (abs_sub_le _ ((e.left.1+e.right.1)/2) _).trans ?_
    linarith only [delta,mid l.1.1 u.1.1]
  have hx' : |e.X-e.x₂| ≤ 3*s/2 := by
    rw [x₂]
    refine (abs_sub_le _ ((e.left.1+e.right.1)/2) _).trans ?_
    linarith only [delta,mid l.2.1 u.2.1]
  have hy : |e.y₁| ≤ 3*s/2 := by
    rw [y₁,y,z₁]
    linarith only [mid l.1.2 u.1.2,pos]
  have hy' : |e.v| ≤ 3*s/2 := by
    rw [v,y,z₂]
    linarith only [mid l.2.2 u.2.2,pos]
  have hj : |e.u₁| ≤ 28*(3*s/2) := (e.jrange.solveU hx hy sm).2
  have hk := (e.krange.solveU hx' hy' sm).2
  rw [X,e.krange.uniqueU e.box_bounds.1 e.box_bounds.2 rfl] at hk
  apply e.compare (r := 42*s) (by positivity) (by linarith only [small])
    (by linarith only [lp,a.side_le p]) (by linarith only [hj]) (by linarith only [hy,pos])
    (by linarith only [hk]) (by linarith only [hy',pos])
  rw [x₁,z₁,b₁,x₂,z₂,b₂]
  rw [x₁] at hx
  rw [x₂] at hx'
  exact a.mismatch p q (by rwa [lp]) (by rwa [lq])

end Segment
end Thomson.Competitor.Cylinder

