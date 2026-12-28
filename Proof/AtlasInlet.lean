module

public import AtlasSideDisk

@[expose] public section

/-!
# Incoming sides of a grid leaf

The east or north leaf takes the correction on a shared side. Thus a
leaf has at most two corrections. Both use the same unperturbed grid
in the same mixed square, even if the two side widths differ.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Blend Filter Topology

variable {P Q : DyadicSquare} {s L h γ : ℝ} {v : Bool}

/-- Signed coordinate measured from the south (false) or west (true)
side. The other coordinate is the along-edge displacement. -/
def wall (Q : DyadicSquare) (s : ℝ) (v : Bool) (p : Grid) :=
  if v then p.1-Q.x+s/2 else p.2-Q.y+s/2

theorem wall_dist (Q : DyadicSquare) (s : ℝ) (v : Bool) (p q : Grid) :
    |wall Q s v p - wall Q s v q| ≤ dist p q := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  cases v <;> simp only [wall,Bool.false_eq_true,ite_false,ite_true,
    add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- The original physical grid associated to the mixed point p. -/
def unmixed {Q : DyadicSquare} (hq : Q.Regular) (p : Grid) : Grid :=
  (hq.jet.longitude Q.x p.1 p.2,p.2+hq.jet.z)

namespace CommonSide

structure Across (c : CommonSide P Q s) (v : Bool) : Prop where
  orientation : c.isVertical = v
  arrival : ∀ t, wall Q s v (c.point t) = 0 ∧ wall Q s (!v) (c.point t) = t
  departure : ∀ t, wall P s v (c.point t) = s ∧ wall P s (!v) (c.point t) = t

theorem horizontal_across (lp : P.side = s) (lq : Q.side = s)
    (x : P.x = Q.x) (y : P.y+s = Q.y) :
    (horizontal lp lq x y).Across false := by
  constructor
  · simp [isVertical,horizontal]
  · intro t
    simp only [wall,horizontal,Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
    constructor <;> linarith only [x,y]
  · intro t
    simp only [wall,horizontal,Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
    constructor <;> ring

theorem vertical_across (lp : P.side = s) (lq : Q.side = s)
    (x : P.x+s = Q.x) (y : P.y = Q.y) :
    (vertical lp lq x y).Across true := by
  constructor
  · simp [isVertical,vertical]
  · intro t
    simp only [wall,vertical,Bool.false_eq_true,ite_false,Bool.not_true,ite_true]
    constructor <;> linarith only [x,y]
  · intro t
    simp only [wall,vertical,Bool.false_eq_true,ite_false,Bool.not_true,ite_true]
    constructor <;> ring

theorem Across.coords {c : CommonSide P Q s} (a : c.Across v)
    (hq : Q.Regular) (p : Grid) :
    c.coords hq.jet Q.x p =
      (wall Q s (!v) (unmixed hq p),wall Q s v (unmixed hq p)) := by
  have b := a.arrival 0
  have e := c.coords_sub hq.jet Q.x 0 p
  rw [sub_zero,a.orientation] at e
  refine Eq.trans e ?_
  cases v <;> simp only [wall,unmixed,Bool.false_eq_true,ite_false,ite_true,
    Bool.not_true,Bool.not_false] at b ⊢ <;> apply Prod.ext <;>
      dsimp only <;> linarith only [b]

end CommonSide

/-- One actual incoming side. A missing side, on a root boundary, is
represented separately by the empty option. -/
structure Inlet (Q : DyadicSquare) (hq : Q.Regular) (s L h γ : ℝ) (v : Bool) where
  P : DyadicSquare
  hp : P.Regular
  size : P.side = s
  c : CommonSide P Q s
  across : c.Across v
  w : ℝ
  d : Subdivision s w
  b : c.Pieces d hp hq h
  large : w ≤ L
  gs : γ ≤ w/4

/-- A common closed rectangle for the possible support of either edge.
The actual normal width may be smaller. -/
def band (Q : DyadicSquare) (s L : ℝ) (v : Bool) (z : Grid) : Prop :=
  |wall Q s v z| ≤ L/4 ∧ L ≤ wall Q s (!v) z ∧ wall Q s (!v) z ≤ s-L

theorem band_excludes {p : Grid} (hL : 0 < L) (inband : band Q s L v p) :
    ¬band Q s L (!v) p := by
  intro other
  linarith only [inband.2.1,(abs_le.mp other.1).2,hL]

namespace Inlet

variable {hq : Q.Regular} (a : Inlet Q hq s L h γ v)

def H : Grid → ℝ := a.b.blend L γ

theorem smooth (hg : 0 < γ) : ContDiff ℝ 3 a.H :=
  edge_smooth a.d (a.c.coords_smooth _ _) hg a.b.H_smooth _

theorem zero_off {p : Grid} (off : ¬band Q s L v (unmixed hq p)) :
    a.H =ᶠ[𝓝 p] fun _ => 0 := by
  refine edge_off a.d (a.c.coords_smooth _ _).continuous a.b.width
    (a.b.width.trans_le a.large) ?_
  rw [a.across.coords]
  intro active
  exact off ⟨active.1.trans (by linarith only [a.large]),active.2⟩

theorem uniform (hg : 0 < γ)
    {p : Grid} (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000) :
    TwoScale a.H p edgeCost h L γ :=
  (a.b.uniform a.large hg a.gs hu hy).resize a.b.pos.le hg le_rfl
    (mul_le_mul_of_nonneg_left a.large edgeCost_pos.le)

end Inlet
end Thomson.Competitor.Cylinder
