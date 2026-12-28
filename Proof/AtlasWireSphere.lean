module

public import AtlasBatch
public import AtlasWire
public import AtlasCylinderBound

@[expose] public section

/-!
# Mapping the complete dyadic grid into the unit sphere

Here h is fixed by the physical radius. The bound on a regular root
makes the actual longitude-height map admissible without any extra
assumptions. The same construction also permits a rotated sphere.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.DyadicLevel
open Set Real DyadicSquare

variable {A : DyadicLevel} {n k : ℕ} {p : Grid}

theorem tile_sub (A : DyadicLevel) (i : A.Node) : (A.tile i).box ⊆ A.root.box := by
  intro p inside
  have h : |(A.tile i).x-A.root.x| ≤ (A.root.side-(A.tile i).side)/2 ∧
      |(A.tile i).y-A.root.y| ≤ (A.root.side-(A.tile i).side)/2 := A.root.fits i.val
  exact ⟨(abs_sub_le _ (A.tile i).x _).trans (by linarith only [inside.1,h.1]),
    (abs_sub_le _ (A.tile i).y _).trans (by linarith only [inside.2,h.2])⟩

theorem root_height (inside : p ∈ A.root.box) : |p.2| ≤ 19/20 := by
  have tri := abs_add_le (p.2-A.root.y) A.root.y
  rw [sub_add_cancel] at tri
  linarith only [tri,inside.2,A.regular.band]

theorem full_length (A : DyadicLevel) : (2:ℝ)^A.level * A.s ≤ 1 := by
  rw [←A.size,mul_div_cancel₀ _ (by positivity)]
  linarith only [A.regular.rotation,abs_nonneg A.root.angle]

def Wire.point (a : A.Wire) := (incoming a.edge).c.point

theorem Wire.inside (a : A.Wire) {t : ℝ} (ht : t ∈ Icc 0 A.s) :
    a.point t ∈ A.root.box :=
  A.tile_sub a.i (((incoming a.edge).c.onSide t ht.1 ht.2).1)

structure Projection (A : DyadicLevel) (n : ℕ) where
  size : 0 < n
  scale : A.h * radius n = 1
  map : Grid → Center
  speed : ∀ p ∈ A.root.box, ∀ q ∈ A.root.box, dist (map p) (map q) ≤ 4*dist p q

namespace Projection

def longitude (A : DyadicLevel) (hn : 0 < n) (scale : A.h * radius n = 1)
    (axis : Center) : Projection A n :=
  ⟨hn,scale,Cylinder.chart axis,fun _ u _ v =>
    chart_chord axis (root_height (A := A) u) (root_height (A := A) v)⟩

variable (g : Projection A n)

include g in
theorem fine : ((2:ℝ)^A.level)^2 ≤ √(radius n) := by
  have hr := radius_pos g.size
  have h4 : ((2:ℝ)^A.level)^4 * A.h ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left A.mesh (by positivity : 0 ≤ ((2:ℝ)^A.level)^4)).trans ?_
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (by positivity) A.side_pos.le) A.full_length 4).trans_eq
      (one_pow _)
  have b := mul_le_mul_of_nonneg_right h4 hr.le
  rw [mul_assoc,g.scale,mul_one,one_mul] at b
  exact le_sqrt_of_sq_le (by rw [←pow_mul]; exact b)

include g in
theorem fine_le : (2:ℝ)^A.level ≤ √(radius n) := by
  have lo : 1 ≤ (2:ℝ)^A.level := one_le_pow₀ (by norm_num)
  exact (le_self_pow₀ lo (by decide : (2:ℕ) ≠ 0)).trans g.fine

include g in
theorem sqrt_large : 1 ≤ √(radius n) :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans g.fine_le

include g in
theorem large : 1 ≤ radius n := by
  have le := pow_le_pow_left₀ zero_le_one g.sqrt_large 2
  rwa [one_pow,sq_sqrt (radius_pos g.size).le] at le

include g in
theorem taper_length : √(radius n) * A.L = 2 := by
  have e : √(radius n) * √A.h = 1 := by
    rw [←sqrt_mul (radius_pos g.size).le,mul_comm,g.scale,sqrt_one]
  unfold L
  linarith only [e]

theorem wire_bound (a : A.Wire) {t u : ℝ} (ht : t ∈ Icc 0 A.s) (hu : u ∈ Icc 0 A.s) :
    dist (g.map (a.point t)) (g.map (a.point u)) ≤ 4*|t-u| := by
  have step := g.speed _ (a.inside ht) _ (a.inside hu)
  rwa [Wire.point,CommonSide.dist_point] at step

def lines (k : ℕ) : Network.Batch (Wire.At A k) A.s :=
  ⟨A.side_pos.le,fun a t => g.map (a.val.point t),fun a _ ht _ hu => g.wire_bound a.val ht hu⟩

def terminal {A : DyadicLevel} (v : Bool) (t : ℝ) := if v then A.s - t else t

theorem terminal_inside (A : DyadicLevel) (v : Bool) {t : ℝ} (ht : t ∈ Icc 0 (3*A.L)) :
    terminal (A := A) v t ∈ Icc 0 A.s := by
  cases v <;> simp only [terminal,Bool.false_eq_true,ite_false,ite_true,mem_Icc] <;>
    constructor <;> linarith only [ht.1,ht.2,A.ends,A.taper]

def ends : Network.Batch (A.Wire × Bool) (3*A.L) where
  pos := mul_nonneg (by norm_num) A.taper.le
  path i t := g.map (i.1.point (terminal (A := A) i.2 t))
  speed i t ht u hu := by
    refine (g.wire_bound i.1 (terminal_inside A i.2 ht) (terminal_inside A i.2 hu)).trans_eq ?_
    rcases i with ⟨a,v⟩
    cases v
    · rfl
    · simp only [terminal,ite_true,sub_sub_sub_cancel_left,abs_sub_comm u t]

end Projection
end Thomson.Competitor.Cylinder.DyadicLevel
