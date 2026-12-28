module

public import AtlasFiber

@[expose] public section

/-!
# Two triangular coordinate maps and their inverses

Use the sup metric throughout. The grid uses physical coordinates, while
the mixed rectangle uses the offset of the height from the leaf center.
Its two images need not be convex. All Lipschitz bounds are global on
these images because each comparison can be made on the mixed rectangle.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Set Function

structure MixedBox where
  r : ℝ
  s : ℝ
  z : ℝ
  X : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  first : BoxFiber r s X
  second : BoxFiber s r (fun Y u => V u Y)

namespace MixedBox

variable (b : MixedBox) {p q : ℝ × ℝ}

def Q : Set (ℝ × ℝ) := {p | |p.1| < b.r ∧ |p.2| < b.s}
def grid (p : ℝ × ℝ) : ℝ × ℝ := (b.X p.1 p.2, p.2+b.z)
def label (p : ℝ × ℝ) : ℝ × ℝ := (p.1, b.V p.1 p.2)
def source := b.grid '' b.Q
def target := b.label '' b.Q
def fromGrid := invFunOn b.grid b.Q
def fromLabel := invFunOn b.label b.Q
def forward := b.label ∘ b.fromGrid
def backward := b.grid ∘ b.fromLabel

theorem mem_source (p : ℝ × ℝ) :
    p ∈ b.source ↔ |p.2-b.z| < b.s ∧
      p.1 ∈ Ioo (b.X (-b.r) (p.2-b.z)) (b.X b.r (p.2-b.z)) := by
  constructor
  · rintro ⟨⟨u,Y⟩,⟨hu,hy⟩,rfl⟩
    change |u| < b.r at hu
    change |Y| < b.s at hy
    simp only [grid,add_sub_cancel_right]
    rw [← b.first.image hy.le]
    exact ⟨hy,u,abs_lt.mp hu,rfl⟩
  · rintro ⟨hy,hx⟩
    obtain ⟨u,⟨hu,eq⟩,_⟩ := b.first.existsUnique hy.le hx
    exact ⟨(u,p.2-b.z),⟨hu,hy⟩,Prod.ext eq (sub_add_cancel _ _)⟩

theorem mem_target (p : ℝ × ℝ) :
    p ∈ b.target ↔ |p.1| < b.r ∧ p.2 ∈ Ioo (b.V p.1 (-b.s)) (b.V p.1 b.s) := by
  constructor
  · rintro ⟨⟨u,Y⟩,⟨hu,hy⟩,rfl⟩
    change |u| < b.r at hu
    change |Y| < b.s at hy
    simp only [label]
    rw [← b.second.image hu.le]
    exact ⟨hu,Y,abs_lt.mp hy,rfl⟩
  · rintro ⟨hu,hv⟩
    obtain ⟨Y,⟨hy,eq⟩,_⟩ := b.second.existsUnique hu.le hv
    exact ⟨(p.1,Y),⟨hu,hy⟩,Prod.ext rfl eq⟩

private theorem compare {u v y z x w : ℝ}
    (a : |x-w| ≤ 7*(|u-v|+|y-z|)) (c : |u-v| ≤ 4*(|x-w|+7*|y-z|)) :
    max |x-w| |y-z| ≤ 14*max |u-v| |y-z| ∧
    max |u-v| |y-z| ≤ 32*max |x-w| |y-z| := by
  have hu := le_max_left |u-v| |y-z|
  have hy := le_max_right |u-v| |y-z|
  have hx := le_max_left |x-w| |y-z|
  have hz := le_max_right |x-w| |y-z|
  exact ⟨max_le (by linarith only [a,hu,hy]) (by linarith only [hy,abs_nonneg (y-z)]),
    max_le (by linarith only [c,hx,hz]) (by linarith only [hz,abs_nonneg (y-z)])⟩

theorem grid_bounds (hp : p ∈ b.Q) (hq : q ∈ b.Q) :
    dist (b.grid p) (b.grid q) ≤ 14*dist p q ∧
    dist p q ≤ 32*dist (b.grid p) (b.grid q) := by
  simp only [Prod.dist_eq,Real.dist_eq,grid,add_sub_add_right_eq_sub]
  exact compare (b.first.bounds hp.1.le hp.2.le hq.1.le hq.2.le).1
    (b.first.bounds hp.1.le hp.2.le hq.1.le hq.2.le).2

theorem label_bounds (hp : p ∈ b.Q) (hq : q ∈ b.Q) :
    dist (b.label p) (b.label q) ≤ 14*dist p q ∧
    dist p q ≤ 32*dist (b.label p) (b.label q) := by
  have pair := b.second.bounds hp.2.le hp.1.le hq.2.le hq.1.le
  simp only [Prod.dist_eq,Real.dist_eq,label]
  rw [max_comm |p.1-q.1|,max_comm |p.1-q.1|]
  exact compare pair.1 pair.2

theorem grid_inj : InjOn b.grid b.Q := by
  intro p hp q hq eq
  have step := (b.grid_bounds hp hq).2
  rw [eq,dist_self,mul_zero] at step
  exact dist_le_zero.mp step

theorem label_inj : InjOn b.label b.Q := by
  intro p hp q hq eq
  have step := (b.label_bounds hp hq).2
  rw [eq,dist_self,mul_zero] at step
  exact dist_le_zero.mp step

theorem fromGrid_grid (hp : p ∈ b.Q) : b.fromGrid (b.grid p) = p :=
  b.grid_inj.leftInvOn_invFunOn hp

theorem fromLabel_label (hp : p ∈ b.Q) : b.fromLabel (b.label p) = p :=
  b.label_inj.leftInvOn_invFunOn hp

theorem fromGrid_spec (hp : p ∈ b.source) :
    b.fromGrid p ∈ b.Q ∧ b.grid (b.fromGrid p) = p :=
  invFunOn_pos hp

theorem fromLabel_spec (hp : p ∈ b.target) :
    b.fromLabel p ∈ b.Q ∧ b.label (b.fromLabel p) = p :=
  invFunOn_pos hp

theorem fromGrid_bound (hp : p ∈ b.source) (hq : q ∈ b.source) :
    dist (b.fromGrid p) (b.fromGrid q) ≤ 32*dist p q := by
  obtain ⟨mp,ep⟩ := b.fromGrid_spec hp
  obtain ⟨mq,eq⟩ := b.fromGrid_spec hq
  simpa only [ep,eq] using (b.grid_bounds mp mq).2

theorem fromLabel_bound (hp : p ∈ b.target) (hq : q ∈ b.target) :
    dist (b.fromLabel p) (b.fromLabel q) ≤ 32*dist p q := by
  obtain ⟨mp,ep⟩ := b.fromLabel_spec hp
  obtain ⟨mq,eq⟩ := b.fromLabel_spec hq
  simpa only [ep,eq] using (b.label_bounds mp mq).2

theorem forward_grid (hp : p ∈ b.Q) : b.forward (b.grid p) = b.label p := by
  rw [forward,comp_apply,b.fromGrid_grid hp]

theorem backward_label (hp : p ∈ b.Q) : b.backward (b.label p) = b.grid p := by
  rw [backward,comp_apply,b.fromLabel_label hp]

theorem forward_spec (hp : p ∈ b.source) :
    b.forward p ∈ b.target ∧ b.backward (b.forward p) = p := by
  obtain ⟨q,hq,rfl⟩ := hp
  rw [b.forward_grid hq]
  exact ⟨⟨q,hq,rfl⟩,b.backward_label hq⟩

theorem backward_spec (hp : p ∈ b.target) :
    b.backward p ∈ b.source ∧ b.forward (b.backward p) = p := by
  obtain ⟨q,hq,rfl⟩ := hp
  rw [b.backward_label hq]
  exact ⟨⟨q,hq,rfl⟩,b.forward_grid hq⟩

theorem forward_bound (hp : p ∈ b.source) (hq : q ∈ b.source) :
    dist (b.forward p) (b.forward q) ≤ 448*dist p q := by
  have d := (b.label_bounds (b.fromGrid_spec hp).1 (b.fromGrid_spec hq).1).1
  unfold forward
  simp only [comp_apply]
  linarith only [d,b.fromGrid_bound hp hq]

theorem backward_bound (hp : p ∈ b.target) (hq : q ∈ b.target) :
    dist (b.backward p) (b.backward q) ≤ 448*dist p q := by
  have d := (b.grid_bounds (b.fromLabel_spec hp).1 (b.fromLabel_spec hq).1).1
  unfold backward
  simp only [comp_apply]
  linarith only [d,b.fromLabel_bound hp hq]

end MixedBox
end Thomson.Competitor.Cylinder

