module

public import AtlasGlobeSite
public import AtlasLocal

@[expose] public section

/-!
# The longitude branch has a Lipschitz inverse inside the common clearance

First use the angular chord to control distance modulo a full turn.
At a point of positive depth, crossing the longitude cut then costs
more than the chord allowed by the hypothesis.
-/

noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Set DyadicGeo

private theorem angular_lower {x y a : ℝ} (ha : |a| ≤ π) (hc : cos a = cos (x-y)) :
    a^2/4 ≤ (cos x-cos y)^2+(sin x-sin y)^2 := by
  have c : 1/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ pi_pos.le pi_le_four 2]
  have h := cos_le_one_sub_mul_cos_sq ha
  rw [hc,cos_sub] at h
  linarith only [h,mul_le_mul_of_nonneg_right c (sq_nonneg a),
    sin_sq_add_cos_sq x,sin_sq_add_cos_sq y]

private theorem radius_lower {a : ℝ} (ha : |a| ≤ 3/4) :
    latClamp a = a ∧ 1/2 ≤ latRadius a := by
  have e := latClamp_eq (h := a) (abs_le.mp (ha.trans (by norm_num)))
  have low : a^2 ≤ (3/4:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  refine ⟨e,?_⟩
  rw [latRadius,e]
  exact le_sqrt_of_sq_le (by linarith only [low])

theorem chart_inverse_mod (z : Center) {p q : Grid}
    (hp : |p.2| ≤ 3/4) (hq : |q.2| ≤ 3/4)
    {a : ℝ} (ha : |a| ≤ π) (hc : cos a = cos (p.1-q.1)) :
    max |a| |p.2-q.2| ≤ 4 * dist (chart z p) (chart z q) := by
  obtain ⟨xp,lp⟩ := radius_lower hp
  obtain ⟨xq,lq⟩ := radius_lower hq
  have h : 1/4 ≤ latRadius p.2*latRadius q.2 := by
    linarith only [mul_le_mul lp lq (by norm_num) (by linarith only [lp])]
  have b := mul_le_mul h (angular_lower ha hc) (by positivity) (by linarith only [h])
  rw [max_le_iff]
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,chart_chord_sq,xp,xq]
    linarith only [b,sq_nonneg (p.2-q.2),sq_nonneg (latRadius p.2-latRadius q.2)]
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,chart_chord_sq,xp,xq]
    linarith only [b,sq_nonneg (p.2-q.2),sq_nonneg (latRadius p.2-latRadius q.2),sq_nonneg a]

theorem chart_inverse (z : Center) {p q : Grid}
    (hp : |p.2| ≤ 3/4) (hq : |q.2| ≤ 3/4) (ha : |p.1-q.1| ≤ π) :
    dist p q ≤ 4 * dist (chart z p) (chart z q) := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact chart_inverse_mod z hp hq ha rfl

namespace Globe.Mesh

theorem point_dist {m n : ℕ} (g : Mesh m n) {y z : Center}
    (pos : 0 < g.depth y) (near : dist y z ≤ g.depth y/32) :
    dist (point y) (point z) ≤ 4*dist y z := by
  have same := g.select_stable pos near
  have ez : chart (pole (select y)) (point z) = z := by rw [←same,point_eq]
  have small : |(point y).1 - (point z).1| ≤ π := by
    by_contra! large
    have long := point_longitude z
    have margin := g.branch_margin y
    let b := 2*π - |(point y).1 - (point z).1|
    have lo : g.depth y/4 ≤ b := by
      dsimp [b]
      rcases le_total (point y).1 (point z).1 with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [long.2,margin.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [long.1,margin.2]
    have hb : |b| ≤ π := by
      rw [abs_of_nonneg (by linarith only [lo,pos])]
      dsimp [b]
      linarith only [large]
    have hc : cos b = cos ((point y).1 - (point z).1) := by
      rw [show b = 2*π - |(point y).1 - (point z).1| from rfl,cos_two_pi_sub,cos_abs]
    have h := chart_inverse_mod (pole (select y)) (point_height y) (point_height z) hb hc
    rw [point_eq,ez] at h
    linarith only [(max_le_iff.mp h).1,le_abs_self b,lo,pos,near]
  have h := chart_inverse (pole (select y)) (point_height y) (point_height z) small
  rwa [point_eq,ez] at h

end Globe.Mesh
end Thomson.Competitor.Cylinder

/-!
# Relative labels from close spherical samples

In a common branch the two forward maps differ by an exact lattice
translation. This gives a label with a size bound and uniform separation
even for the samples immediately next to the discarded region.
-/
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Planar Real

variable {m n : ℕ} {y z : Center} {M : ℝ} (g : Mesh m n)

theorem node_upper (v : Index) : nodeRadius v ≤ 2 * ‖node v‖ := by
  rw [nodeRadius,quad_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,sqrt_le_iff]
  let b := max |(node v).1| |(node v).2|
  have fst : (node v).1^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_max_left |(node v).1| |(node v).2|) 2
  have snd : (node v).2^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_max_right |(node v).1| |(node v).2|) 2
  exact ⟨by positivity,by linarith only [fst,snd,sq_nonneg b]⟩

theorem node_injective : Function.Injective node := by
  intro i j h
  by_contra ne
  have a : i-j ≠ (0,0) := sub_ne_zero.mpr ne
  have b := (nodeRadius_one a).trans (node_upper _)
  rw [node_sub,h,sub_self,norm_zero] at b
  norm_num at b

theorem relative_label (bound : Good M) (one : y ∈ g.samples M)
    (two : z ∈ g.samples M) (near : radius n * dist y z ≤ g.cuts.d y/1000000000) :
    ∃ v : Index, nodeRadius v ≤ 3584 * (radius n * dist y z) ∧
      nodeRadius v ≤ g.cuts.d y/131072 ∧ g.sphere y (node v) = z := by
  have deep := g.deep_at bound one.2
  have close : dist y z ≤ g.depth y/1000000000 := by
    have h := mul_le_mul_of_nonneg_left near g.pos.le
    rw [←mul_assoc,g.scale,one_mul,←mul_div_assoc] at h
    exact h
  have sh : dist y z ≤ g.depth y/32 := by linarith only [close,deep.positive]
  have pd := g.point_dist deep.positive sh
  have near' : dist (point z) (point y) ≤ g.depth y/128 := by
    rw [dist_comm]
    linarith only [pd,close,deep.positive]
  have inside := (g.disk_control deep near').1
  have eq : project y (point z) = z := by
    rw [project,←g.select_stable deep.positive sh,point_eq]
  obtain ⟨b,translate⟩ := g.local_label deep near'
  obtain ⟨i,hi⟩ := one.1
  obtain ⟨j,hj⟩ := two.1
  rw [eq,hj] at translate
  let v := j-b-i
  have shift_eq : g.shift y (node v) = (g.patch y).forward (point z) := by
    rw [Mesh.shift,hi,show v = j-b-i from rfl,node_sub,node_sub,smul_sub,smul_sub,translate]
    abel
  have d := (g.patch y).forward_bound inside (g.center_source deep)
  rw [←shift_eq] at d
  change dist (g.shift y (node v)) (g.label y) ≤ _ at d
  rw [g.shift_dist,dist_comm (point z)] at d
  have cost : ‖node v‖ ≤ 1792 * (radius n * dist y z) := by
    apply le_of_mul_le_mul_left _ g.pos
    rw [mul_left_comm g.h,←mul_assoc g.h,g.scale,one_mul]
    linarith only [d,pd]
  have r := (node_upper v).trans (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 2))
  refine ⟨v,by linarith only [r],by linarith only [r,near,one.2,bound.2],?_⟩
  rw [sphere,inverse,shift_eq,((g.patch y).forward_spec inside).2,eq]

theorem separation (bound : Good M) (one : y ∈ g.samples M)
    (two : z ∈ g.samples M) (ne : y ≠ z) : 1/10000 ≤ radius n * dist y z := by
  by_contra! close
  obtain ⟨v,h,_,e⟩ := g.relative_label bound one two
    (by linarith only [close,one.2,bound.2])
  have nonzero : v ≠ (0,0) := by
    rintro rfl
    rw [show node (0,0) = 0 by simp [node,Planar.site],g.sphere_zero (g.deep_at bound one.2)] at e
    exact ne e
  linarith only [nodeRadius_one nonzero,h,close]

end Thomson.Competitor.Cylinder.Globe.Mesh
