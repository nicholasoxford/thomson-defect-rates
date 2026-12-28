module

public import AtlasGlobeRoot
public import AtlasCylinderTile
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-!
# Covering the sphere with two longitude-height frames

Use axis 0 if its absolute height is at most 3/4. In the other
region axis 1 automatically satisfies the same bound. Heights at
the change of frame occur on the boundary of the first rectangle.
Every frame uses exactly the branch of the proved area formula.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe
open Real Set DyadicGeo Spherical Spherical.Zonal RoundCenter

variable {m n : ℕ} {p q : Grid} {y : Center}

def pole (v : Bool) : Center :=
  ⟨axis (if v then 1 else 0),by
    simp [axis]⟩

theorem pole_height (v : Bool) (y : Center) :
    height (pole v) y = y.val (if v then 1 else 0) :=
  axis_l _ _

def select (y : Center) := decide (3/4 < |height (pole false) y|)

theorem band (y : Center) : |height (pole (select y)) y| ≤ 3/4 := by
  by_cases b : 3/4 < |height (pole false) y|
  · rw [show select y = true by simp [select,b],pole_height]
    rw [pole_height] at b
    change 3/4 < |y.val 0| at b
    change |y.val 1| ≤ 3/4
    have unit : ‖y.val‖^2 = 1 := by rw [y.property,one_pow]
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at unit
    simp only [Real.norm_eq_abs,sq_abs] at unit
    by_contra! large
    have u := pow_le_pow_left₀ (by norm_num) b.le 2
    have v := pow_le_pow_left₀ (by norm_num) large.le 2
    rw [sq_abs] at u v
    linarith only [unit,u,v,sq_nonneg (y.val 2)]
  · rw [show select y = false by simp [select,b]]
    exact le_of_not_gt b

theorem longitude_exists (v : Bool) (y : Center) :
    ∃ x ∈ Ioc 0 (2*π), Cylinder.chart (pole v) (x,height (pole v) y) = y := by
  obtain ⟨x,hx⟩ := latitude_exists (pole v) y
  have pos : 0 < 2*π := by positivity
  let i := toIocDiv pos 0 x
  have t := sub_toIocDiv_zsmul_mem_Ioc pos 0 x
  rw [zero_add] at t
  exact ⟨x-i • (2*π),t,((latitude_periodic (pole v) (height (pole v) y)).sub_zsmul_eq (x := x) i).trans hx⟩

def point (y : Center) : Grid :=
  ((longitude_exists (select y) y).choose,height (pole (select y)) y)

theorem point_longitude (y : Center) : (point y).1 ∈ Ioc 0 (2*π) :=
  (longitude_exists (select y) y).choose_spec.1

theorem point_height (y : Center) : |(point y).2| ≤ 3/4 := band y

theorem point_box (y : Center) : point y ∈ Cylinder.box :=
  ⟨point_longitude y,by
    constructor <;> linarith only [abs_le.mp (point_height y)]⟩

theorem point_eq (y : Center) : Cylinder.chart (pole (select y)) (point y) = y :=
  (longitude_exists (select y) y).choose_spec.2

theorem point_cover (m : ℕ) (y : Center) :
    ∃ a : Part m, a.1 = select y ∧ point y ∈ (root a).box :=
  cover m (select y)
    ⟨(point_longitude y).1.le,by linarith only [pi_le_four,(point_longitude y).2]⟩
    (point_height y)

theorem recover (v : Bool) (box : q ∈ Cylinder.box) (top : q.2 < 1)
    (same : select (Cylinder.chart (pole v) q) = v) :
    point (Cylinder.chart (pole v) q) = q := by
  have eq := point_eq (Cylinder.chart (pole v) q)
  rw [same] at eq
  exact chart_unique (point_box _) box top eq

def cost (m : ℕ) := (Fintype.card (Part m):ℝ)*128

namespace Mesh

variable (g : Mesh m n)

def projection (a : Part m) : DyadicLevel.Projection (g.grid a) n :=
  DyadicLevel.Projection.longitude _ g.size g.scale (pole a.1)

def localCuts (a : Part m) : Cuts n g.level 128 := (g.projection a).cuts

def cuts : Cuts n g.level (cost m) := by
  letI : Nonempty (Part m) := ⟨false,⟨0,by omega⟩,⟨0,by omega⟩⟩
  exact Cuts.gather g.localCuts

theorem depth_le (a : Part m) (y : Center) : g.cuts.d y ≤ (g.projection a).cuts.d y := by
  let _ : Nonempty (Part m) := ⟨false,⟨0,by omega⟩,⟨0,by omega⟩⟩
  exact Cuts.gather_le g.localCuts a y

theorem depth_cap (y : Center) : g.h*g.cuts.d y ≤ √g.h := by
  obtain ⟨a,_,_⟩ := point_cover m y
  exact (mul_le_mul_of_nonneg_left (g.depth_le a y) g.pos.le).trans ((g.projection a).cap y)

theorem lift {a : Part m} (chart : a.1 = select y) (inside : point y ∈ (root a).box) :
    (g.grid a).Clear (point y) (g.h*g.cuts.d y) := by
  apply (g.projection a).clear inside
  have eq : (g.projection a).map (point y) = y := by
    change Cylinder.chart (pole a.1) (point y) = _
    rw [chart,point_eq]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (g.depth_le a y) g.pos.le

end Mesh
end Thomson.Competitor.Cylinder.Globe
