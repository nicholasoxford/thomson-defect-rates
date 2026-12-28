module

public import AtlasWireCuts

@[expose] public section

/-!
# Physical depth certifies the regularized charts

The clipped spherical depth gives all grid clearance inequalities and
keeps the full disk inside the root. Smaller depths are allowed so that
the same proof applies after adding the cuts of other roots.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.DyadicLevel.Projection
open Real Set Planar Blend

variable {A : DyadicLevel} {n : ℕ} {p z : Grid} {ℓ r : ℝ} (g : Projection A n)

theorem cap (y : Center) : A.h*g.cuts.d y ≤ √A.h := by
  have hh := A.pos
  refine (mul_le_mul_of_nonneg_left
    (depthFrom_cap g.size g.cuts.offsets y) hh.le).trans ?_
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (radius_pos g.size).le,pow_two,mul_assoc,g.scale,mul_one]

theorem offset_le (inside : p ∈ A.root.box) (other : z ∈ A.root.box)
    (source : (g.map z,r) ∈ g.cuts.sources) :
    A.h*g.cuts.d (g.map p) ≤ A.h*r+4*dist p z := by
  have bound := depthFrom_le g.size g.cuts.offsets source (g.map p)
  refine (mul_le_mul_of_nonneg_left bound A.pos.le).trans ?_
  change A.h*(r+radius n*dist (g.map z) (g.map p)) ≤ _
  rw [mul_add,←mul_assoc,g.scale,one_mul,dist_comm (g.map z)]
  exact add_le_add le_rfl (g.speed p inside z other)

theorem initial_le (inside : p ∈ A.root.box) (other : z ∈ A.root.box)
    (source : g.map z ∈ g.initial.near 0) :
    A.h*g.cuts.d (g.map p) ≤ 4*dist p z := by
  have h := g.offset_le inside other (r := 0) (Or.inl ⟨rfl,source⟩)
  rwa [mul_zero,zero_add] at h

theorem clear (inside : p ∈ A.root.box) (le : ℓ ≤ A.h*g.cuts.d (g.map p)) :
    A.Clear p ℓ := by
  constructor
  · intro i j v e t lo hi
    let a : A.Wire := ⟨i,j,v,e⟩
    refine le.trans (g.offset_le inside (a.inside ⟨lo,hi⟩) ?_)
    exact Or.inr ⟨a.depth,a.lt,Or.inr ⟨rfl,g.on_line ⟨a,rfl⟩ ⟨lo,hi⟩⟩⟩
  · intro i j v e k hk
    let a : A.Wire := ⟨i,j,v,e⟩
    obtain ⟨x,y,u⟩ := (incoming e).d.bounds (incoming e).b.width k
    have h := g.offset_le inside (a.inside ⟨x.trans y,u⟩) (r := 0)
      (Or.inr ⟨a.depth,a.lt,Or.inl ⟨rfl,g.tip_mem ⟨a,rfl⟩ k hk⟩⟩)
    rw [mul_zero,zero_add] at h
    exact le.trans h
  · intro i j v e t lo hi terminal
    let a : A.Wire := ⟨i,j,v,e⟩
    exact le.trans (g.initial_le inside (a.inside ⟨lo,hi⟩) (g.end_mem a lo hi terminal))

theorem frame_margin (inside : p ∈ A.root.box) (le : ℓ ≤ A.h*g.cuts.d (g.map p))
    (v : Bool) :
    ℓ/4 ≤ wall A.root A.root.side v p ∧
      wall A.root A.root.side v p ≤ A.root.side-ℓ/4 := by
  have bounds (w : Bool) : wall A.root A.root.side w p ∈ Icc 0 A.root.side := by
    cases w <;> simp only [wall,ite_true,Bool.false_eq_true,ite_false,mem_Icc] <;>
      constructor <;> linarith only [abs_le.mp inside.1,abs_le.mp inside.2]
  let t := wall A.root A.root.side (!v) p
  have bound (b : Bool) : ℓ ≤ 4*|wall A.root A.root.side v p-endpoint A.root.side b| := by
    have d := g.initial_le inside (A.frame_inside v b (bounds (!v)))
      (g.frame_mem v b (bounds (!v)))
    refine (le.trans d).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [wall_dist_iff A.root A.root.side v,(A.frame_wall v b t).1,(A.frame_wall v b t).2,
      sub_self,abs_zero]
    exact ⟨le_rfl,abs_nonneg _⟩
  have left := bound false
  have right := bound true
  rw [show endpoint A.root.side false = 0 from rfl,sub_zero,abs_of_nonneg (bounds v).1] at left
  rw [show endpoint A.root.side true = A.root.side from rfl,
    abs_of_nonpos (sub_nonpos.mpr (bounds v).2)] at right
  constructor <;> linarith only [left,right]

theorem disk_inside (inside : p ∈ A.root.box) (le : ℓ ≤ A.h*g.cuts.d (g.map p))
    (near : dist z p ≤ ℓ/128) : z ∈ A.root.box := by
  have mx := g.frame_margin inside le true
  have my := g.frame_margin inside le false
  have pos := dist_nonneg.trans near
  simp only [wall,ite_true,Bool.false_eq_true,ite_false] at mx my
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at near
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [mx,my,abs_le.mp near.1,abs_le.mp near.2,pos]

theorem reference (inside : p ∈ A.root.box)
    (deep : 10*CommonSide.edgeFactor ≤ r) (le : r ≤ g.cuts.d (g.map p)) :
    let ℓ := A.h*r
    ∃ i : A.Node, p ∈ (A.tile i).box ∧
      (∀ z : Grid, dist z p ≤ ℓ/128 →
        let F := A.chart i
        let q := F.patch.fromGrid z
        z ∈ A.root.box ∧ z ∈ F.patch.source ∧
        TwoScale F.H q edgeCost A.h A.L (ℓ/8)) ∧
      ∀ j : A.Node, A.Meets j p ℓ → ∃ b : Index, ∀ z : Grid, dist z p ≤ ℓ/128 →
        z ∈ (A.chart j).patch.source ∧
        (A.chart j).patch.forward z = (A.chart i).patch.forward z + A.h • node b := by
  have depth := mul_le_mul_of_nonneg_left le A.pos.le
  have floor : 10*A.γ ≤ A.h*r := by
    unfold γ
    linarith only [mul_le_mul_of_nonneg_left deep A.pos.le]
  obtain ⟨i,hi,control,agree⟩ := (g.clear inside depth).reference floor
    (depth.trans (g.cap _)) inside
  exact ⟨i,hi,fun z close => ⟨g.disk_inside inside depth close,control z close⟩,agree⟩

end Thomson.Competitor.Cylinder.DyadicLevel.Projection
