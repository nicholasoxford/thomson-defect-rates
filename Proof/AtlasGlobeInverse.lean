module

public import AtlasGlobeDisk

@[expose] public section

/-!
# Full target disks for the spherical inverse

Work against the actual mixed point over the disk center. The inverse
label map has room in the mixed square even when the center label is
not small enough for a fixed box about zero in its image.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Set Planar Blend

theorem MixedBox.target_room (M : MixedBox) (side : M.r = M.s) {q x : Grid}
    (u : |q.1| ≤ M.s/2) (v : |q.2| ≤ M.s/2)
    (near : dist x (M.label q) ≤ M.s/128) : x ∈ M.target := by
  have pos := M.second.pos
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at near
  have xx : |x.1-q.1| ≤ M.s/128 := near.1
  have yy : |x.2-M.V q.1 q.2| ≤ M.s/128 := near.2
  have X : |x.1| < M.r := by
    rw [abs_lt]
    constructor <;> linarith only [abs_le.mp xx,abs_le.mp u,side,pos]
  have U : |q.1| ≤ M.r := by linarith only [u,side,pos]
  have V : |q.2| ≤ M.s := by linarith only [v,pos]
  have same : |M.V x.1 q.2-M.V q.1 q.2| ≤ 7*(M.s/128) :=
    (M.second.across V X.le U).trans (by linarith only [xx])
  have base : |M.s| ≤ M.s := (abs_of_pos pos).le
  obtain ⟨a,⟨ha,_⟩,left⟩ := M.second.along
    (by rw [abs_neg]; exact base : |-M.s| ≤ M.s) V X.le
  obtain ⟨b,⟨hb,_⟩,right⟩ := M.second.along V base X.le
  have l : 0 ≤ q.2 - -M.s := by linarith only [abs_le.mp v,pos]
  have r : 0 ≤ M.s-q.2 := by linarith only [abs_le.mp v,pos]
  rw [M.mem_target]
  refine ⟨X,?_,?_⟩
  · linarith only [abs_le.mp v,abs_le.mp same,abs_le.mp yy,pos,left,
      mul_le_mul_of_nonneg_right ha l]
  · linarith only [abs_le.mp v,abs_le.mp same,abs_le.mp yy,pos,right,
      mul_le_mul_of_nonneg_right hb r]

namespace LeafChart
variable {Q : DyadicSquare} {hq : Q.Regular} {s L h γ : ℝ}
    (F : LeafChart Q hq s L h γ) {z : Grid}

theorem center_room (inside : z ∈ Q.box) (step : edgeCost*h ≤ s/2) :
    let q := F.patch.fromGrid z
    |q.1| ≤ 14*s ∧ |q.2| ≤ s := by
  have pos : 0 < s := F.size ▸ Q.pos
  have x : |z.1-Q.x| ≤ s/2 := inside.1.trans_eq (congrArg (fun u : ℝ => u/2) F.size)
  have y : |z.2-hq.jet.z| ≤ s/2 := inside.2.trans_eq (congrArg (fun u : ℝ => u/2) F.size)
  have src := F.contains (z := z) (by linarith only [x,pos])
    (by change |z.2-hq.jet.z| ≤ _; linarith only [y,pos])
  let q := F.patch.fromGrid z
  have shift : dist (unmixed hq q) z ≤ s/2 := (F.unshift src).trans step
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at shift
  have X : |hq.jet.longitude Q.x q.1 q.2-Q.x| ≤ s :=
    (abs_sub_le _ z.1 _).trans (by
      have d : |hq.jet.longitude Q.x q.1 q.2-z.1| ≤ s/2 := shift.1
      linarith only [x,d])
  have Y : |q.2| ≤ s := by
    have d : |q.2+hq.jet.z-z.2| ≤ s/2 := shift.2
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp d,abs_le.mp y]
  have box := (F.patch.fromGrid_spec src).1
  exact ⟨hq.range.centered_longitude box.1.le box.2.le X Y,Y⟩

end LeafChart

namespace Globe.Mesh
variable {m n : ℕ} {y : Center} {v : Grid} (g : Mesh m n)

theorem depth_side (y : Center) : g.depth y ≤ g.s := by
  have b : √g.h ≤ g.s^2 := sqrt_le_iff.mpr
    ⟨sq_nonneg _,by rw [←pow_mul]; exact g.fine⟩
  exact (g.depth_cap y).trans (b.trans (by
    linarith only [g.side,mul_le_mul_of_nonneg_left g.tiny g.side.le]))

theorem center_source (deep : g.Deep y) : point y ∈ (g.patch y).source :=
  (g.disk_control deep (q := point y)
    (by rw [dist_self]; exact div_nonneg deep.positive.le (by norm_num))).1

theorem center_target (deep : g.Deep y) : g.label y ∈ (g.patch y).target :=
  ((g.patch y).forward_spec (g.center_source deep)).1

def shift (y : Center) (v : Grid) := g.label y + g.h • v

def inverse (y : Center) (v : Grid) := (g.patch y).backward (g.shift y v)

def sphere (y : Center) (v : Grid) := project y (g.inverse y v)

theorem shift_dist (y : Center) (v : Grid) :
    dist (g.shift y v) (g.label y) = g.h*‖v‖ := by
  rw [shift,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos g.pos]

def Fits (g : Mesh m n) (y : Center) (v : Grid) : Prop := ‖v‖ ≤ g.cuts.d y/65536

theorem shift_size (fit : g.Fits y v) : dist (g.shift y v) (g.label y) ≤ g.depth y/65536 := by
  rw [g.shift_dist,depth,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left fit g.pos.le

theorem target (deep : g.Deep y) (fit : g.Fits y v) : g.shift y v ∈ (g.patch y).target := by
  let F := (g.grid (owner m y)).chart (g.leaf y)
  have width : edgeCost*g.h ≤ g.s/2 := by
    have bud : 16*edgeCost*g.h ≤ (g.grid (owner m y)).γ := F.budget
    linarith only [bud,deep.threshold (owner m y),g.depth_side y,g.side]
  have center := F.center_room (g.leaf_mem y) width
  let q := (g.patch y).fromGrid (point y)
  have u : |q.1| ≤ 14*g.s := center.1
  have w : |q.2| ≤ g.s := center.2
  refine (g.patch y).target_room (q := q) rfl ?_ ?_ ?_
  · change |q.1| ≤ (1/10000:ℝ)/2
    linarith only [u,g.tiny]
  · change |q.2| ≤ (1/10000:ℝ)/2
    linarith only [w,g.tiny]
  · change dist (g.shift y v) (g.label y) ≤ (1/10000:ℝ)/128
    linarith only [g.shift_size fit,g.depth_side y,g.tiny]

theorem inverse_dist (deep : g.Deep y) (fit : g.Fits y v) :
    dist (g.inverse y v) (point y) ≤ 448*(g.h*‖v‖) := by
  have b := (g.patch y).backward_bound (g.target deep fit) (g.center_target deep)
  rw [g.shift_dist] at b
  have eq : (g.patch y).backward (g.label y) = point y :=
    ((g.patch y).forward_spec (g.center_source deep)).2
  rw [eq] at b
  exact b

theorem inverse_near (deep : g.Deep y) (fit : g.Fits y v) :
    dist (g.inverse y v) (point y) ≤ g.depth y/128 := by
  have b := g.shift_size fit
  rw [g.shift_dist] at b
  linarith only [g.inverse_dist deep fit,b,deep.positive]

theorem inverse_label (deep : g.Deep y) (fit : g.Fits y v) :
    ∃ i : Index, g.label (g.sphere y v) = g.shift y v + g.h • node i := by
  obtain ⟨i,e⟩ := g.local_label deep (g.inverse_near deep fit)
  have f : (g.patch y).forward (g.inverse y v) = g.shift y v :=
    ((g.patch y).backward_spec (g.target deep fit)).2
  rw [f] at e
  exact ⟨i,e⟩

end Globe.Mesh
end Thomson.Competitor.Cylinder
