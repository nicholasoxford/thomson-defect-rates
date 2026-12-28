module

public import AtlasGlobeCover

@[expose] public section

/-!
# The common spherical depth clears both frame changes and the longitude branch

The switching latitude and the zero meridian are already part of
the projected root boundaries. By periodicity the latter also protects
longitude 2π. No extra network is required.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Real Set DyadicGeo Spherical RoundCenter

variable {m n : ℕ} {p q : Grid} {y z : Center} (g : Mesh m n)

def depth (y : Center) := g.h*g.cuts.d y

theorem depth_nonneg (y : Center) : 0 ≤ g.depth y := mul_nonneg g.pos.le (g.cuts.nonneg y)

theorem depth_lip (y z : Center) : g.depth y ≤ g.depth z + dist y z := by
  have b := mul_le_mul_of_nonneg_left (g.cuts.lip y z) g.pos.le
  rwa [mul_add,←mul_assoc,g.scale,one_mul] at b

theorem width_bound (y : Center) : g.depth y ≤ 1/4 := by
  have h : g.h ≤ g.s^4 := g.fine
  have a : √g.h ≤ g.s^2 := sqrt_le_iff.mpr ⟨sq_nonneg _,by rw [←pow_mul]; exact h⟩
  exact (g.depth_cap y).trans (a.trans
    ((pow_le_pow_left₀ g.side.le g.tiny 2).trans (by norm_num)))

theorem root_margin {a : Part m} (inside : p ∈ (root a).box) (v : Bool) :
    g.depth (chart (pole a.1) p)/4 ≤ wall (root a) (spacing m) v p ∧
    wall (root a) (spacing m) v p ≤ spacing m-g.depth (chart (pole a.1) p)/4 :=
  (g.projection a).frame_margin inside
    (mul_le_mul_of_nonneg_left (g.depth_le a _) g.pos.le) v

theorem rect_margin (v : Bool) (hx : p.1 ∈ Icc 0 (8:ℝ)) (hy : |p.2| ≤ 3/4) :
    let d := g.depth (chart (pole v) p)
    d/4 ≤ p.1 ∧ -3/4+d/4 ≤ p.2 ∧ p.2 ≤ 3/4-d/4 := by
  obtain ⟨a,rfl,inside⟩ := cover m v hx hy
  have x := g.root_margin inside true
  have y := g.root_margin inside false
  simp only [wall,ite_true,Bool.false_eq_true,ite_false] at x y
  refine ⟨?_,?_,?_⟩ <;> linarith only [x,y,root_bounds a]

theorem switch_zero (y : Center) (on : |height (pole false) y| = 3/4) : g.depth y = 0 := by
  obtain ⟨x,hx,eq⟩ := longitude_exists false y
  have a := g.rect_margin (p := (x,height (pole false) y)) false
    ⟨hx.1.le,by change x ≤ _; linarith only [hx.2,pi_le_four]⟩ on.le
  dsimp only at a
  rw [eq] at a
  rcases le_total 0 (height (pole false) y) with pos|neg
  · rw [abs_of_nonneg pos] at on
    linarith only [on,a.2.2,g.depth_nonneg y]
  · rw [abs_of_nonpos neg] at on
    linarith only [on,a.2.1,g.depth_nonneg y]

theorem seam_zero (v : Bool) {b : ℝ} (hb : |b| ≤ 3/4) :
    g.depth (chart (pole v) (0,b)) = 0 ∧ g.depth (chart (pole v) (2*π,b)) = 0 := by
  have eq : chart (pole v) (2*π,b) = chart (pole v) (0,b) := by
    simpa only [chart,zero_add] using latitude_periodic (pole v) b 0
  have zero : g.depth (chart (pole v) (0,b)) = 0 :=
    le_antisymm (by
      have h : g.depth (chart (pole v) (0,b))/4 ≤ 0 :=
        (g.rect_margin (p := (0,b)) v ⟨le_rfl,by norm_num⟩ hb).1
      linarith only [h]) (g.depth_nonneg _)
  rw [eq]
  exact ⟨zero,zero⟩

theorem branch_margin (y : Center) :
    g.depth y/4 ≤ (point y).1 ∧ (point y).1 ≤ 2*π-g.depth y/4 := by
  let p := point y
  let v := select y
  have hx : p.1 ∈ Ioc 0 (2*π) := point_longitude y
  have hy : |p.2| ≤ 3/4 := point_height y
  have eq : chart (pole v) p = y := point_eq y
  have a := g.rect_margin (p := p) v ⟨hx.1.le,by linarith only [hx.2,pi_le_four]⟩ hy
  dsimp only at a
  rw [eq] at a
  refine ⟨a.1,?_⟩
  have b := g.depth_lip y (chart (pole v) (2*π,p.2))
  rw [(g.seam_zero v hy).2,zero_add] at b
  have small : |p.2| ≤ 19/20 := by linarith only [hy]
  have c := chart_chord (pole v) (p := p) (q := (2*π,p.2)) small small
  rw [eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_self,abs_zero,
    max_eq_left (abs_nonneg _),abs_of_nonpos (sub_nonpos.mpr hx.2)] at c
  change p.1 ≤ _
  linarith only [b,c]

theorem switch_gap (y : Center) :
    g.depth y ≤ 4*|(|height (pole false) y|-3/4)| := by
  let a := height (pole false) y
  change g.depth y ≤ 4*|(|a|-3/4)|
  by_cases small : |a| ≤ 19/20
  · obtain ⟨x,_,eq⟩ := longitude_exists false y
    let b : ℝ := if 0 ≤ a then 3/4 else -(3/4)
    have hb : |b| = 3/4 := by unfold b; split <;> norm_num
    have gap : |a-b| = |(|a|-3/4)| := by
      unfold b
      split
      next h => rw [abs_of_nonneg h]
      next h =>
        rw [abs_of_neg (not_le.mp h),show -a-3/4 = -(a- -(3/4)) by ring,abs_neg]
    let z := chart (pole false) (x,b)
    have cut : g.depth z = 0 := by
      apply g.switch_zero
      change |height (pole false) (latitude (pole false) b x)| = _
      rw [latitude_height _ (show b ∈ Icc (-1:ℝ) 1 from
        abs_le.mp (hb.le.trans (by norm_num)))]
      exact hb
    have lip := g.depth_lip y z
    rw [cut,zero_add] at lip
    have c := chart_chord (pole false) (p := (x,a)) (q := (x,b)) small
      (hb.le.trans (by norm_num))
    change dist (chart (pole false) (x,a)) z ≤ 4*dist (x,a) (x,b) at c
    change chart (pole false) (x,a) = y at eq
    rw [eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_self,abs_zero,
      max_eq_right (abs_nonneg _),gap] at c
    exact lip.trans c
  · linarith only [g.width_bound y,le_abs_self (|a|-3/4),not_le.mp small]

theorem select_stable (positive : 0 < g.depth y) (near : dist y z ≤ g.depth y/32) :
    select z = select y := by
  have lipschitz : |height (pole false) y-height (pole false) z| ≤ dist y z := by
    change _ ≤ dist y.val z.val
    rw [height,height,←inner_sub_right]
    simpa only [(pole false).property,one_mul,dist_eq_norm] using
      abs_real_inner_le_norm (pole false).val (y.val-z.val)
  have diff := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans (lipschitz.trans near))
  have gap := g.switch_gap y
  unfold select
  by_cases h : 3/4 < |height (pole false) y|
  · rw [abs_of_pos (sub_pos.mpr h)] at gap
    have zgt : 3/4 < |height (pole false) z| := by linarith only [positive,gap,diff]
    simp [zgt,h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))] at gap
    have zle : ¬ 3/4 < |height (pole false) z| := by linarith only [positive,gap,diff]
    simp [zle,h]

end Thomson.Competitor.Cylinder.Globe.Mesh
