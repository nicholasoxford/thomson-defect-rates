module

public import AtlasGlobeCuts

@[expose] public section

/-!
# Single-valued labels on the actual sphere

Choose one owner for each boundary point. All its labels on the disk
of a deep point agree with the center chart modulo the triangular
lattice. Every estimate is for the common depth of the finite union.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe
open Real Set DyadicGeo Planar Blend

variable {m n : ℕ} {y z : Center} {p q : Grid}

def owner (m : ℕ) (y : Center) : Part m := (point_cover m y).choose

theorem owner_axis (m : ℕ) (y : Center) : (owner m y).1 = select y :=
  (point_cover m y).choose_spec.1

theorem owner_mem (m : ℕ) (y : Center) : point y ∈ (root (owner m y)).box :=
  (point_cover m y).choose_spec.2

private theorem unique_index {N : ℕ} (i j : Fin N) {t s b : ℝ} (hs : 0 < s)
    (one : |t-(b+i.val*s+s/2)| < s/2) (two : |t-(b+j.val*s+s/2)| ≤ s/2) : i = j := by
  rcases lt_trichotomy i.val j.val with a|a|a
  · have small : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast a
    linarith only [abs_lt.mp one,abs_le.mp two,mul_le_mul_of_nonneg_right small hs.le]
  · exact Fin.ext a
  · have small : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast a
    linarith only [abs_lt.mp one,abs_le.mp two,mul_le_mul_of_nonneg_right small hs.le]

theorem root_unique {a b : Part m} (axis : a.1 = b.1)
    (interior : ∀ v, 0 < wall (root a) (spacing m) v p ∧
      wall (root a) (spacing m) v p < spacing m)
    (other : p ∈ (root b).box) : a = b := by
  have x := interior true
  have y := interior false
  simp only [wall,root,ite_true,Bool.false_eq_true,ite_false] at x y
  apply Prod.ext axis
  apply Prod.ext
  · apply unique_index _ _ (b := 0) (t := p.1) (spacing_pos m)
    · rw [zero_add,abs_lt]
      constructor <;> linarith only [x]
    · rw [zero_add]
      exact other.1
  · apply unique_index _ _ (b := -3/4) (t := p.2) (spacing_pos m)
    · rw [abs_lt]
      constructor <;> linarith only [y]
    · exact other.2

def project (y : Center) : Grid → Center := chart (pole (select y))

theorem project_point (y : Center) : project y (point y) = y := point_eq y

namespace Mesh

variable (g : Mesh m n)

def Deep (g : Mesh m n) (y : Center) := 10*CommonSide.edgeFactor ≤ g.cuts.d y

theorem Deep.positive {g : Mesh m n} (deep : g.Deep y) : 0 < g.depth y :=
  mul_pos g.pos ((mul_pos (by norm_num) CommonSide.edgeFactor_pos).trans_le deep)

def leaf (g : Mesh m n) (y : Center) : (g.grid (owner m y)).Node :=
  ((g.grid (owner m y)).cover (owner_mem m y)).choose

theorem leaf_mem (y : Center) : point y ∈ ((g.grid (owner m y)).tile (g.leaf y)).box :=
  ((g.grid (owner m y)).cover (owner_mem m y)).choose_spec

def patch (y : Center) := ((g.grid (owner m y)).chart (g.leaf y)).patch
def label (y : Center) := (g.patch y).forward (point y)

theorem local_owner (deep : g.Deep y) (near : dist q (point y) ≤ g.depth y/128) :
    q ∈ Cylinder.box ∧ q.2 < 1 ∧ point (project y q) = q ∧
      owner m (project y q) = owner m y ∧ dist y (project y q) ≤ g.depth y/32 := by
  have pos := deep.positive
  let a := owner m y
  have base : chart (pole a.1) (point y) = y := by
    rw [show a.1 = select y from owner_axis _ _,point_eq]
  have openBox (v : Bool) : 0 < wall (root a) (spacing m) v q ∧
      wall (root a) (spacing m) v q < spacing m := by
    have margin := g.root_margin (owner_mem m y) v
    change g.depth (chart (pole a.1) (point y))/4 ≤ wall (root a) (spacing m) v (point y) ∧
      wall (root a) (spacing m) v (point y) ≤ spacing m-g.depth (chart (pole a.1) (point y))/4 at margin
    rw [base] at margin
    have bound := (wall_dist (root a) (spacing m) v _ _).trans near
    constructor <;> linarith only [margin,abs_le.mp bound,pos]
  have xy := near
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at xy
  have yy : |q.2| ≤ 19/20 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp xy.2,abs_le.mp (point_height y),g.width_bound y]
  have long : q.1 ∈ Ioc 0 (2*π) := by
    constructor <;> linarith only [abs_le.mp xy.1,g.branch_margin y,pos]
  have box : q ∈ Cylinder.box := ⟨long,by constructor <;> linarith only [abs_le.mp yy]⟩
  have top : q.2 < 1 := by linarith only [abs_le.mp yy]
  have d : dist y (project y q) ≤ g.depth y/32 := by
    have small : |(point y).2| ≤ 19/20 := (point_height y).trans (by norm_num)
    have step := chart_chord (pole (select y)) yy small
    rw [point_eq,dist_comm] at step
    exact step.trans (by linarith only [near])
  have same := g.select_stable pos d
  have eq : point (project y q) = q := recover _ box top same
  refine ⟨box,top,eq,?_,d⟩
  have now := owner_mem m (project y q)
  rw [eq] at now
  exact (root_unique ((owner_axis m y).trans
    (((owner_axis m (project y q)).trans same).symm)) openBox now).symm

theorem Deep.threshold {g : Mesh m n} (deep : g.Deep y) (a : Part m) :
    10*(g.grid a).γ ≤ g.depth y := by
  change 10*(CommonSide.edgeFactor*g.h) ≤ g.h*g.cuts.d y
  linarith only [mul_le_mul_of_nonneg_left (show 10*CommonSide.edgeFactor ≤ g.cuts.d y from deep)
    g.pos.le]

theorem disk_control (deep : g.Deep y) (near : dist q (point y) ≤ g.depth y/128) :
    let F := (g.grid (owner m y)).chart (g.leaf y)
    let u := F.patch.fromGrid q
    q ∈ (g.patch y).source ∧
    ‖iteratedFDeriv ℝ 1 F.potential.H u‖ ≤ edgeCost*g.h ∧
    ‖iteratedFDeriv ℝ 2 F.potential.H u‖ ≤ 8*edgeCost*g.h/g.depth y ∧
    ‖iteratedFDeriv ℝ 3 F.potential.H u‖ ≤ 64*edgeCost*g.h/(g.depth y)^2 :=
  (g.lift (owner_axis m y) (owner_mem m y)).derivatives (deep.threshold _)
    (g.depth_cap y) (g.leaf_mem y) near

private theorem leaf_at (z : Center) (a : Part m) (eq : owner m z = a) :
    ∃ j : (g.grid a).Node, point z ∈ ((g.grid a).tile j).box ∧
      g.patch z = ((g.grid a).chart j).patch := by
  subst a
  exact ⟨g.leaf z,g.leaf_mem z,rfl⟩

theorem local_translation (deep : g.Deep y) (near : dist q (point y) ≤ g.depth y/128) :
    ∃ b : Index, ∀ x : Grid, dist x (point y) ≤ g.depth y/128 →
      x ∈ (g.patch y).source ∧ x ∈ (g.patch (project y q)).source ∧
      (g.patch (project y q)).forward x = (g.patch y).forward x + g.h • node b := by
  obtain ⟨_,_,eq,own,_⟩ := g.local_owner deep near
  obtain ⟨j,touch,patch⟩ := g.leaf_at _ _ own
  rw [eq] at touch
  rw [patch]
  exact (g.lift (owner_axis m y) (owner_mem m y)).transfer (deep.threshold _)
    (g.depth_cap y) (g.leaf_mem y) ⟨q,touch,near⟩

theorem local_label (deep : g.Deep y) (near : dist q (point y) ≤ g.depth y/128) :
    ∃ b : Index, g.label (project y q) = (g.patch y).forward q + g.h • node b := by
  obtain ⟨b,period⟩ := g.local_translation deep near
  refine ⟨b,?_⟩
  rw [label,(g.local_owner deep near).2.2.1]
  exact (period q near).2.2

end Mesh
end Thomson.Competitor.Cylinder.Globe
