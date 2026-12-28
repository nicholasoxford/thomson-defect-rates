module

public import AtlasSubdivision

@[expose] public section

/-! # An actual line of intervals on a common side -/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

structure CommonSide (p q : DyadicSquare) (s : ℝ) where
  point : ℝ → Vec
  onSide : ∀ u, 0 ≤ u → u ≤ s → point u ∈ p.box ∩ q.box
  straight : ∀ u v,
      ((point v).1 - (point u).1 = v-u ∧ (point v).2 - (point u).2 = 0) ∨
      ((point v).1 - (point u).1 = 0 ∧ (point v).2 - (point u).2 = v-u)

namespace CommonSide
variable {p q : DyadicSquare} {s w h : ℝ}

def horizontal (lp : p.side = s) (lq : q.side = s) (x : p.x = q.x)
    (y : p.y + s = q.y) : CommonSide p q s where
  point u := (p.x-s/2+u,p.y+s/2)
  onSide u lo hi := by
    simp only [Set.mem_inter_iff,DyadicSquare.box,Set.mem_ofPred_eq,abs_le]
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;> linarith only [lo,hi,lp,lq,x,y]
  straight u v := Or.inl ⟨by dsimp; ring,sub_self _⟩

def vertical (lp : p.side = s) (lq : q.side = s) (x : p.x + s = q.x)
    (y : p.y = q.y) : CommonSide p q s where
  point u := (p.x+s/2,p.y-s/2+u)
  onSide u lo hi := by
    simp only [Set.mem_inter_iff,DyadicSquare.box,Set.mem_ofPred_eq,abs_le]
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;> linarith only [lo,hi,lp,lq,x,y]
  straight u v := Or.inr ⟨sub_self _,by dsimp; ring⟩

variable (c : CommonSide p q s) (d : Subdivision s w) (hw : 0 < w)

include hw in
theorem start_mem (i : ℕ) : c.point (d.start i) ∈ p.box ∩ q.box := by
  obtain ⟨a,b,g⟩ := d.bounds hw i
  exact c.onSide _ a (b.trans g)

include hw in
theorem end_mem (i : ℕ) : c.point (d.finish i) ∈ p.box ∩ q.box := by
  obtain ⟨a,b,g⟩ := d.bounds hw i
  exact c.onSide _ (a.trans b) g

theorem direction (i : ℕ) :
    ((c.point (d.finish i)).1 - (c.point (d.start i)).1 = d.len ∧
      (c.point (d.finish i)).2 - (c.point (d.start i)).2 = 0) ∨
    ((c.point (d.finish i)).1 - (c.point (d.start i)).1 = 0 ∧
      (c.point (d.finish i)).2 - (c.point (d.start i)).2 = d.len) := by
  simpa only [Subdivision.finish,add_sub_cancel_left] using c.straight (d.start i) (d.finish i)


include hw in
theorem segments (hp : p.Regular) (hq : q.Regular)
    (lp : p.side = s) (lq : q.side = s) (hs : s ≤ 1/2000000)
    (cost : w^2 ≤ h) (mesh : h ≤ 1/100000000000) :
    ∃ chain : ℕ → Segment h,
      (∀ i, (chain i).w = d.len ∧ (chain i).compatible p q ∧
        (chain i).left = c.point (d.start i) ∧ (chain i).right = c.point (d.finish i)) ∧
      (chain 0).left = c.point 0 ∧ (chain (d.count-1)).right = c.point s ∧
      ∀ i, i+1 < d.count → (chain i).right = (chain (i+1)).left := by
  have pos := hw.trans_le d.bot
  have short : d.len^2 ≤ 4*h := by
    linarith only [pow_le_pow_left₀ pos.le d.top 2,cost]
  let chain (i : ℕ) : Segment h :=
    interval hp hq _ _ lp lq hs (c.start_mem d hw i) (c.end_mem d hw i)
      pos short mesh (c.direction d i)
  refine ⟨chain,fun i => ⟨rfl,?_,rfl,rfl⟩,?_,?_,?_⟩
  · exact interval_compatible hp hq _ _ lp lq hs (c.start_mem d hw i) (c.end_mem d hw i)
      pos short mesh (c.direction d i)
  · exact congrArg c.point d.initial
  · exact congrArg c.point d.final
  · intro i hi
    exact congrArg c.point (d.consecutive hi)

end CommonSide

end Thomson.Competitor.Cylinder

