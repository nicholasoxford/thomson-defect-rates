module

public import AtlasMatched
public import AtlasTaylorBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! # Construction of the actual cubic attached to a leaf -/
noncomputable section
namespace Thomson.Competitor.DyadicSquare
open Real Cylinder

structure Regular (a : DyadicSquare) : Prop where
  band : |a.y| + a.side/2 ≤ 9/10
  rotation : |a.angle| + a.side/2 ≤ 1/4

variable {a : DyadicSquare}

theorem Regular.descend (h : a.Regular) (p : Path) : (a.leaf p).Regular := by
  constructor
  · have t := abs_add_le ((a.leaf p).y-a.y) a.y
    rw [sub_add_cancel] at t
    linarith only [t,(a.fits p).2,h.band]
  · have t := abs_add_le ((a.leaf p).angle-a.angle) a.angle
    rw [sub_add_cancel] at t
    linarith only [t,h.rotation,a.angle_size p (by linarith only [h.band])]

theorem Regular.p (h : a.Regular) : 1/10 ≤ 1-a.y^2 := by
  have y : |a.y| ≤ 9/10 := by linarith only [h.band,a.pos]
  have q := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs] at q
  linarith only [q]

theorem Regular.c (h : a.Regular) : 1/2 ≤ cos a.angle := by
  have y : |a.angle| ≤ 1/4 := by linarith only [h.rotation,a.pos]
  have q := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs] at q
  linarith only [q,one_sub_sq_div_two_le_cos (x := a.angle)]

def Regular.jet (h : a.Regular) := Jet.ofAngle a.y a.angle
  (by linarith only [h.p]) (by linarith only [h.c])

theorem Regular.ang (h : a.Regular) : arctan h.jet.b = a.angle := by
  apply arctan_tan
  all_goals linarith only [one_le_pi_div_two,h.rotation,a.pos,abs_le.mp (show |a.angle| ≤ 1/4
    by linarith only [h.rotation,a.pos])]

theorem Regular.range (h : a.Regular) : h.jet.Range := by
  have ang : |a.angle| ≤ 1/4 := by linarith only [h.rotation,a.pos]
  have cp : 0 < cos a.angle := by linarith only [h.c]
  have pp : 0 < 1-a.y^2 := by linarith only [h.p]
  refine ⟨h.p,?_,?_⟩
  · change 1 ≤ (√(1-a.y^2)*cos a.angle)⁻¹
    apply one_le_inv₀ (by positivity) |>.mpr
    exact (mul_le_of_le_one_left cp.le (sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))).trans (cos_le_one _)
  · change |tan a.angle| ≤ 1/2
    rw [tan_eq_sin_div_cos,abs_div,abs_of_pos cp,div_le_iff₀ cp]
    linarith only [abs_sin_le_abs (x := a.angle),ang,h.c]

end Thomson.Competitor.DyadicSquare


namespace Thomson.Competitor.Cylinder
open Planar
variable {p q : DyadicSquare} {h s w : ℝ}

/-- An arbitrary axis-aligned interval on the common edge of regular
equal-size leaves determines a concrete pair of cubic charts. -/
def interval (hp : p.Regular) (hq : q.Regular) (a b : Vec)
    (lp : p.side = s) (lq : q.side = s) (hs : s ≤ 1/2000000)
    (ha : a ∈ p.box ∩ q.box) (hb : b ∈ p.box ∩ q.box)
    (hw : 0 < w) (short : w^2 ≤ 4*h) (mesh : h ≤ 1/100000000000)
    (along : (b.1-a.1=w ∧ b.2-a.2=0) ∨ (b.1-a.1=0 ∧ b.2-a.2=w)) :
    Segment h where
  j := hp.jet
  k := hq.jet
  jrange := hp.range
  krange := hq.range
  x₁ := p.x
  x₂ := q.x
  left := a
  right := b
  w := w
  pos := hw
  small := short
  mesh := mesh
  along := along
  near₁ := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha.1.1,abs_le.mp hb.1.1,lp,hs]
  height₁ := by
    change |(a.2+b.2)/2-p.y| ≤ _
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha.1.2,abs_le.mp hb.1.2,lp,hs]
  loX := by linarith only [ha.2.1,lq,hs]
  hiX := by linarith only [hb.2.1,lq,hs]
  loY := by change |a.2-q.y| ≤ _; linarith only [ha.2.2,lq,hs]
  hiY := by change |b.2-q.y| ≤ _; linarith only [hb.2.2,lq,hs]

theorem interval_compatible (hp : p.Regular) (hq : q.Regular) (a b : Vec)
    (lp : p.side = s) (lq : q.side = s) (hs : s ≤ 1/2000000)
    (ha : a ∈ p.box ∩ q.box) (hb : b ∈ p.box ∩ q.box)
    (hw : 0 < w) (short : w^2 ≤ 4*h) (mesh : h ≤ 1/100000000000)
    (along : (b.1-a.1=w ∧ b.2-a.2=0) ∨ (b.1-a.1=0 ∧ b.2-a.2=w)) :
    (interval hp hq a b lp lq hs ha hb hw short mesh along).compatible p q :=
  ⟨rfl,rfl,hp.ang,rfl,rfl,hq.ang⟩

end Thomson.Competitor.Cylinder

