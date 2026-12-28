module

public import GeoStarCone
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# A clean star covers its chord ball

In the sector found by maximizing a supporting functional, test the ray
against the sum of the projected spoke vectors. It has positive scalar
product with both spokes and vanishes on the center. This bounds the sum
of the two nonnegative coefficients. A second test against the center
forces its coefficient to be strictly positive. Normalizing the three
coefficients gives a point of the flat face on the same positive ray.
-/
noncomputable section
namespace Thomson.FineStar.Cycle
open LocalGap DyadicGeo

variable {σ : ℝ} {v w z p : Point}

private theorem spoke_estimate (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hs : 0 < σ) (small : σ ≤ 1/100)
    (rad : 999/1000*σ ≤ dist v w ∧ dist v w ≤ 1001/1000*σ) :
    99/100*σ^2 ≤ ‖proj v w‖^2 ∧ ‖proj v w‖ ≤ 1001/1000*σ := by
  have lower := proj_lower hv hw (by linarith only [rad.2,small])
  have low : 996/1000*σ ≤ ‖proj v w‖ := by linarith only [lower,rad.1,hs]
  constructor
  · linarith only [pow_le_pow_left₀ (by positivity) low 2,sq_nonneg σ]
  · refine le_trans ?_ rad.2
    apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    rw [RadialStars.proj_sq hv hw]
    linarith only [sq_nonneg (dist v w ^ 2)]

private theorem cross_estimate (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hs : 0 < σ) (small : σ ≤ 1/100)
    (rw' : 999/1000*σ ≤ dist v w ∧ dist v w ≤ 1001/1000*σ)
    (rz : 999/1000*σ ≤ dist v z ∧ dist v z ≤ 1001/1000*σ)
    (rim : dist w z ≤ 101/100*σ) :
    47/100*σ^2 ≤ inner ℝ (proj v w) (proj v z) := by
  have ww : dist v w ^ 2 ≤ 2*σ^2 := by
    linarith only [pow_le_pow_left₀ dist_nonneg rw'.2 2, sq_nonneg σ]
  have zz : dist v z ^ 2 ≤ 1/1000 := by
    linarith only [pow_le_pow_left₀ dist_nonneg
      (show dist v z ≤ 1001/100000 by linarith only [rz.2,small]) 2]
  have prod := mul_le_mul ww zz (sq_nonneg _) (by positivity)
  linarith only [chord_identity hv hw hz,prod,pow_le_pow_left₀ dist_nonneg rim 2,
    pow_le_pow_left₀ (by positivity) rw'.1 2,pow_le_pow_left₀ (by positivity) rz.1 2,sq_nonneg σ]

private theorem center_positive (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hp : ‖p‖ = 1) (hs : 0 < σ) (small : σ ≤ 1/100)
    (rw' : 999/1000*σ ≤ dist v w ∧ dist v w ≤ 1001/1000*σ)
    (rz : 999/1000*σ ≤ dist v z ∧ dist v z ≤ 1001/1000*σ)
    (rim : dist w z ≤ 101/100*σ) (near : dist v p ≤ 7/10*σ)
    {A B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) (e : p = A • v + B • w + C • z) :
    0 < A := by
  let g := proj v w + proj v z
  have perp : inner ℝ g v = 0 := by
    simp only [g,proj,inner_add_left,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hv,real_inner_comm v w,real_inner_comm v z]
    ring
  have test (q : Point) : inner ℝ g q = inner ℝ g (proj v q) := by
    rw [proj,inner_sub_right,real_inner_smul_right,perp,mul_zero,sub_zero]
  obtain ⟨wlo,whi⟩ := spoke_estimate hv hw hs small rw'
  obtain ⟨zlo,zhi⟩ := spoke_estimate hv hz hs small rz
  have cross := cross_estimate hv hw hz hs small rw' rz rim
  have gw : 146/100*σ^2 ≤ inner ℝ g w := by
    rw [test w,show g = proj v w + proj v z from rfl,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_comm (proj v w) (proj v z)]
    linarith only [wlo,cross]
  have gz : 146/100*σ^2 ≤ inner ℝ g z := by
    rw [test z,show g = proj v w + proj v z from rfl,inner_add_left,real_inner_self_eq_norm_sq]
    linarith only [zlo,cross]
  have gn : ‖g‖ ≤ 2002/1000*σ := (norm_add_le _ _).trans (by linarith only [whi,zhi])
  have bound : inner ℝ g p ≤ 2002/1000*σ * (7/10*σ) := by
    have h := (real_inner_le_norm g (p-v)).trans (mul_le_mul gn
      (show ‖p-v‖ ≤ 7/10*σ by rwa [← dist_eq_norm, dist_comm]) (norm_nonneg _) (by positivity))
    rwa [inner_sub_right,perp,sub_zero] at h
  rw [e,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,perp,mul_zero] at bound
  have bc : B+C ≤ 98/100 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    linarith only [bound,mul_le_mul_of_nonneg_left gw hb,mul_le_mul_of_nonneg_left gz hc,
      sq_nonneg σ]
  have close : dist v p ≤ 1/100 := by linarith only [near,small]
  have vp : 99/100 ≤ inner ℝ v p := by
    have h := pow_le_pow_left₀ dist_nonneg close 2
    rw [dist_eq_norm,norm_sub_sq_real,hv,hp] at h
    linarith only [h]
  have vw : inner ℝ v w ≤ 1 := by simpa only [hv,hw,mul_one] using real_inner_le_norm v w
  have vz : inner ℝ v z ≤ 1 := by simpa only [hv,hz,mul_one] using real_inner_le_norm v z
  rw [e,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hv] at vp
  linarith only [vp,bc,mul_le_mul_of_nonneg_left vw hb,mul_le_mul_of_nonneg_left vz hc]

variable {n : ℕ} {x : Config n} {η : ℝ} {i : Fin n}
    {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

/-- In the entire closed ball the center has strictly positive barycentric
weight in some consecutive face. The other two weights may vanish. -/
theorem ball_cover (c : Cycle x η i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100)
    (hp : ‖p‖ = 1) (near : dist (x i) p ≤ 7/10*spacing n) :
    ∃ (a : Fin 6) (r : RayBary x p i (y a) (y (a+1))), 0 < r.a := by
  obtain ⟨a,A,B,C,hb,hc,e⟩ := c.sector_cover p
  have hs := Marking.positive_spacing i
  have rad (b : Fin 6) : 999/1000*spacing n ≤ dist (x i) (x (y b)) ∧
      dist (x i) (x (y b)) ≤ 1001/1000*spacing n := by
    obtain ⟨lo,hi⟩ := abs_le.mp (c.star.radii b)
    constructor <;> linarith only [lo,hi,mul_le_mul_of_nonneg_right tol hs.le,hs]
  have rim : dist (x (y a)) (x (y (a+1))) ≤ 101/100*spacing n := by
    have err : 125*η + 21*spacing n^2 ≤ 1/100 := by
      linarith only [tol,pow_le_pow_left₀ hs.le small 2]
    linarith only [(abs_le.mp (c.rim a)).2,mul_le_mul_of_nonneg_right err hs.le]
  have ha := center_positive (unit i) (unit _) (unit _) hp hs small (rad a)
    (rad (a+1)) rim near hb hc e
  have pos : 0 < A+B+C := by positivity
  let l := (A+B+C)⁻¹
  have lp : 0 < l := inv_pos.mpr pos
  have ht : l*A + l*B + l*C = 1 := by
    rw [← mul_add,← mul_add, inv_mul_cancel₀ pos.ne']
  have hr : l • p = (l*A) • x i + (l*B) • x (y a) + (l*C) • x (y (a+1)) := by
    rw [e,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
  exact ⟨a,⟨l,l*A,l*B,l*C,lp,(mul_pos lp ha).le,mul_nonneg lp.le hb,
    mul_nonneg lp.le hc,ht,hr⟩,mul_pos lp ha⟩

end Thomson.FineStar.Cycle

namespace Thomson.DyadicGeo

/-- Feed the barycentric description directly to projected_edges. -/
theorem RayBary.in_hull {n : ℕ} {x : Config n} {p : Point} {i j k : Fin n}
    (r : RayBary x p i j k) :
    r.scale • p ∈ convexHull ℝ ({x i,x j,x k} : Set Point) := by
  let w : Fin 3 → ℝ := ![r.a,r.b,r.c]
  let z : Fin 3 → Point := ![x i,x j,x k]
  have nonneg : ∀ l ∈ Finset.univ, 0 ≤ w l := by
    intro l _
    fin_cases l
    · exact r.a_nonneg
    · exact r.b_nonneg
    · exact r.c_nonneg
  have total : ∑ l, w l = 1 := by rw [Fin.sum_univ_three]; exact r.total
  let T := ({x i,x j,x k} : Set Point)
  have inc : ∀ l ∈ Finset.univ, z l ∈ convexHull ℝ T := by
    intro l _
    apply subset_convexHull ℝ T
    fin_cases l <;> simp [z,T]
  have h := (convex_convexHull ℝ T).sum_mem nonneg total inc
  rw [Fin.sum_univ_three] at h
  rw [r.ray]
  exact h

end Thomson.DyadicGeo

namespace Thomson.FineStar.Cycle

/-- Overlapping closed balls force mutual spokes without an a priori
restriction of the distance between the two centers to the radial band. -/
theorem adjacent_of_near {n : ℕ} {x : Config n} {η : ℝ} {i j : Fin n}
    {y z : Fin 6 → Fin n} {φ ψ : Fin 6 → ℝ} {p : Point}
    (c : Cycle x η i y φ) (d : Cycle x η j z ψ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100) (ne : i ≠ j)
    (hp : ‖p‖ = 1) (hi : dist (x i) p ≤ 7/10*spacing n)
    (hj : dist (x j) p ≤ 7/10*spacing n) :
    (∃ a, y a = j) ∧ (∃ b, z b = i) := by
  obtain ⟨a,r,hr⟩ := c.ball_cover unit tol small hp hi
  obtain ⟨b,s,hs⟩ := d.ball_cover unit tol small hp hj
  obtain ⟨first,second⟩ := c.spokes_of_overlap d r s ne hr hs
  constructor
  · exact first.elim (fun h => ⟨a,h.symm⟩) (fun h => ⟨a+1,h.symm⟩)
  · exact second.elim (fun h => ⟨b,h.symm⟩) (fun h => ⟨b+1,h.symm⟩)

end Thomson.FineStar.Cycle
