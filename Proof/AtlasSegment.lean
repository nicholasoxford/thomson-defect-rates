module

public import AtlasRoot
public import AtlasChordBalance

@[expose] public section

/-! # Construct the chord in the common mixed chart from a physical segment

The physical edge is horizontal or vertical in (longitude,height).
The averaging is done in the unchanged second chart in coordinates
(u,height). A quadratic changes its secant by exactly its differential
at the arithmetic midpoint. This determines the direction used in
the cubic period calculation without following the curve between its ends.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

namespace Jet

theorem secant (j : Jet) (x₀ u y r s w : ℝ) :
    j.longitude x₀ (u+w*r/2) (y+w*s/2) -
    j.longitude x₀ (u-w*r/2) (y-w*s/2) =
      w*(j.A u y*r + j.C u y*s) := by
  unfold longitude A C da dc
  ring

theorem offset (j : Jet) (x₀ u y r s w : ℝ) :
    (j.longitude x₀ (u+w*r/2) (y+w*s/2) +
    j.longitude x₀ (u-w*r/2) (y-w*s/2))/2 - j.longitude x₀ u y =
      w^2/8*(j.m*r^2 + 2*j.n*r*s + j.o*s^2) := by
  unfold longitude
  ring

theorem Range.midpoint_error {j : Jet} (h : j.Range) {r s : ℝ}
    (hr : |r| ≤ 12) (hs : |s| ≤ 1) (w : ℝ) :
    |w^2/8*(j.m*r^2 + 2*j.n*r*s + j.o*s^2)| ≤ 6400*w^2 := by
  obtain ⟨_,hm,hn,ho⟩ := h.third_bounds
  have bd : |j.m*r^2 + 2*j.n*r*s + j.o*s^2| ≤ 51200 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (300:ℝ)*12^2 + 2*300*12*1 + 300*1^2 := by gcongr
      _ ≤ _ := by norm_num
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ w^2/8)]
  exact (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ w^2/8)).trans_eq (by ring)

end Jet

structure Segment (h : ℝ) where
  j : Jet
  k : Jet
  jrange : j.Range
  krange : k.Range
  x₁ : ℝ
  x₂ : ℝ
  left : Vec
  right : Vec
  w : ℝ
  pos : 0 < w
  small : w^2 ≤ 4*h
  mesh : h ≤ 1/100000000000
  near₁ : |(left.1+right.1)/2-x₁| ≤ 1/2000000
  height₁ : |(left.2+right.2)/2-j.z| ≤ 1/1000000
  loX : |left.1-x₂| ≤ 1/1000000
  hiX : |right.1-x₂| ≤ 1/1000000
  loY : |left.2-k.z| ≤ 1/1000000
  hiY : |right.2-k.z| ≤ 1/1000000
  along : (right.1-left.1=w ∧ right.2-left.2=0) ∨
          (right.1-left.1=0 ∧ right.2-left.2=w)

namespace Segment
variable {h : ℝ} (e : Segment h)
def lo := e.k.solveU e.x₂ e.left.1 (e.left.2-e.k.z)
def hi := e.k.solveU e.x₂ e.right.1 (e.right.2-e.k.z)
def u := (e.hi+e.lo)/2
def y := (e.left.2+e.right.2)/2
def v := e.y-e.k.z
def r := (e.hi-e.lo)/e.w
def s := (e.right.2-e.left.2)/e.w
def X := e.k.longitude e.x₂ e.u e.v

theorem ends :
    e.u + e.w*e.r/2 = e.hi ∧ e.u - e.w*e.r/2 = e.lo ∧
    e.v + e.w*e.s/2 = e.right.2-e.k.z ∧ e.v - e.w*e.s/2 = e.left.2-e.k.z := by
  have := e.pos
  unfold u v y r s
  constructor
  · field_simp; ring
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem box_bounds :
    |e.u| ≤ 1/10000 ∧ |e.v| ≤ 1/10000 := by
  have lo : |e.lo| ≤ 28*(1/1000000) := (e.krange.solveU e.loX e.loY le_rfl).2
  have hi : |e.hi| ≤ 28*(1/1000000) := (e.krange.solveU e.hiX e.hiY le_rfl).2
  unfold u v y
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp lo,abs_le.mp hi]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp e.loY,abs_le.mp e.hiY]


theorem placed :
    e.k.longitude e.x₂ (e.u+e.w*e.r/2) (e.v+e.w*e.s/2) = e.right.1 ∧
    e.k.longitude e.x₂ (e.u-e.w*e.r/2) (e.v-e.w*e.s/2) = e.left.1 := by
  obtain ⟨a,b,c,d⟩ := e.ends
  rw [a,b,c,d]
  exact ⟨(e.krange.solveU e.hiX e.hiY le_rfl).1,(e.krange.solveU e.loX e.loY le_rfl).1⟩

theorem directions :
    (1/6 ≤ e.r ∧ e.r ≤ 2 ∧ e.s = 0) ∨ (|e.r| ≤ 12 ∧ e.s = 1) := by
  obtain ⟨_,al,ah,_,ch⟩ := e.krange.mixed_box e.box_bounds.1 e.box_bounds.2
  have ap : 0 < e.k.A e.u e.v := by linarith
  have sec := e.k.secant e.x₂ e.u e.v e.r e.s e.w
  rw [e.placed.1,e.placed.2] at sec
  rcases e.along with ⟨hx,hy⟩|⟨hx,hy⟩
  · have hy' : e.s = 0 := by rw [s,hy,zero_div]
    rw [hx,hy',mul_zero,add_zero] at sec
    have id : 1 = e.k.A e.u e.v*e.r :=
      mul_left_cancel₀ e.pos.ne' ((mul_one e.w).trans sec)
    left
    refine ⟨(mul_le_mul_iff_right₀ ap).mp ?_,(mul_le_mul_iff_right₀ ap).mp ?_,hy'⟩
    · linarith only [id,(abs_le.mp ah).2]
    · linarith only [id,al]
  · have hy' : e.s = 1 := by rw [s,hy,div_self e.pos.ne']
    rw [hx,hy',mul_one] at sec
    have id : e.k.A e.u e.v*e.r + e.k.C e.u e.v = 0 :=
      mul_left_cancel₀ e.pos.ne' (sec.symm.trans (mul_zero e.w).symm)
    right
    refine ⟨abs_le.mpr ⟨(mul_le_mul_iff_right₀ ap).mp ?_,(mul_le_mul_iff_right₀ ap).mp ?_⟩,hy'⟩
    all_goals linarith only [id,al,abs_le.mp ch]

theorem X_close : |e.X - (e.left.1+e.right.1)/2| ≤ 6400*e.w^2 := by
  have b : |e.r| ≤ 12 ∧ |e.s| ≤ 1 := by
    rcases e.directions with ⟨l,a,g⟩|⟨a,g⟩
    · rw [g,abs_zero,abs_le]
      exact ⟨⟨by linarith,by linarith⟩,zero_le_one⟩
    · exact ⟨a,by rw [g,abs_one]⟩
  have q := e.k.offset e.x₂ e.u e.v e.r e.s e.w
  rw [e.placed.1,e.placed.2,add_comm e.right.1] at q
  rw [X,abs_sub_comm,q]
  exact e.krange.midpoint_error b.1 b.2 e.w

theorem X_box : |e.X-e.x₁| ≤ 1/1000000 := by
  have a := abs_sub_le e.X ((e.left.1+e.right.1)/2) e.x₁
  linarith only [a,e.X_close,e.near₁,e.small,e.mesh]


def y₁ := e.y - e.j.z
def u₁ := e.j.solveU e.x₁ e.X e.y₁
def shift : Vec := (e.u-e.u₁,e.k.ordinate e.u e.v-e.j.ordinate e.u₁ e.y₁)

theorem solve : e.j.longitude e.x₁ e.u₁ e.y₁ = e.X ∧ |e.u₁| ≤ 28*(1/1000000) :=
  e.jrange.solveU e.X_box e.height₁ le_rfl

def chord : Chord where
  first := e.j
  second := e.k
  x₁ := e.x₁
  x₂ := e.x₂
  u := e.u
  y₁ := e.y₁
  y₂ := e.v
  r := e.r
  s := e.s
  w := e.w
  τ := e.shift
  base := by
    change e.j.longitude e.x₁ (e.u-(e.u-e.u₁)) e.y₁ = e.X
    rw [sub_sub_cancel,e.solve.1]
  height := by
    simp only [shift,sub_sub_cancel]
    ring

theorem conditions : e.chord.Conditions h := by
  have h1 : |e.u₁| ≤ 1/10000 := by linarith only [e.solve.2]
  have h2 : |e.y₁| ≤ 1/10000 := by
    have ht : |e.y₁| ≤ 1/1000000 := e.height₁
    linarith only [ht]
  obtain ⟨_,a,b,c,_⟩ := e.jrange.mixed_box h1 h2
  refine ⟨e.jrange,e.krange,e.pos,e.small,?_,?_,?_,e.directions⟩
  all_goals simp only [Chord.a,Chord.b,chord,shift,sub_sub_cancel]
  · exact a
  · exact (abs_le.mp b).2
  · exact c

end Segment
end Thomson.Competitor.Cylinder

