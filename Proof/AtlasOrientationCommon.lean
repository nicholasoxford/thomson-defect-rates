module

public import AtlasCoords
public import AtlasSharedSide

@[expose] public section

/-!
# Every common side has a single global orientation

The field straight allows a separate disjunction for every pair of
parameters. Comparing with 0 and 1 forces the same choice everywhere.
Distances to an arbitrary point of the edge can thus be computed in
the coordinates used by the multiplier and by the transition weights.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.CommonSide
open Blend

variable {P Q : DyadicSquare} {s h : ℝ} (c : CommonSide P Q s)

def isVertical : Bool := decide ((c.point 1).1 = (c.point 0).1)

theorem orientation (t : ℝ) :
    if c.isVertical then
      (c.point t).1 = (c.point 0).1 ∧ (c.point t).2 = (c.point 0).2 + t
    else
      (c.point t).1 = (c.point 0).1 + t ∧ (c.point t).2 = (c.point 0).2 := by
  rcases c.straight 0 1 with ⟨a,b⟩|⟨a,b⟩
  · have orient : c.isVertical = false := by
      simp [isVertical,show (c.point 1).1 ≠ (c.point 0).1 by linarith only [a]]
    rw [orient]
    change (c.point t).1 = _ ∧ (c.point t).2 = _
    rcases c.straight 0 t with ⟨u,v⟩|⟨u,v⟩
    · constructor <;> linarith only [u,v]
    rcases c.straight 1 t with ⟨x,y⟩|⟨x,y⟩
    · constructor <;> linarith only [b,y,u,v]
    · exfalso
      linarith only [a,x,u]
  · have orient : c.isVertical = true := by
      simp [isVertical,show (c.point 1).1 = (c.point 0).1 by linarith only [a]]
    rw [orient]
    change (c.point t).1 = _ ∧ (c.point t).2 = _
    rcases c.straight 0 t with ⟨u,v⟩|⟨u,v⟩
    · rcases c.straight 1 t with ⟨x,y⟩|⟨x,y⟩
      · exfalso
        linarith only [b,y,v]
      · constructor <;> linarith only [a,x,u,v]
    · constructor <;> linarith only [u,v]

def coords (j : Jet) (x₂ : ℝ) : Grid → Grid :=
  j.edgeCoords x₂ (c.point 0) c.isVertical

theorem coords_smooth (j : Jet) (x₂ : ℝ) : ContDiff ℝ 3 (c.coords j x₂) :=
  j.edge_smooth _ _ _

theorem coords_bound {j : Jet} (hj : j.Range) (x₂ : ℝ) {p : Grid}
    (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000) :
    CoordBounds (c.coords j x₂) p 40 :=
  hj.edge_bounds _ _ _ hu hy

theorem coords_sub (j : Jet) (x₂ t : ℝ) (p : Grid) :
    ((c.coords j x₂ p).1-t,(c.coords j x₂ p).2) =
    if c.isVertical then
      (p.2+j.z-(c.point t).2,j.longitude x₂ p.1 p.2-(c.point t).1)
    else
      (j.longitude x₂ p.1 p.2-(c.point t).1,p.2+j.z-(c.point t).2) := by
  have o := c.orientation t
  unfold coords Jet.edgeCoords
  cases h : c.isVertical <;> simp [h] at o ⊢ <;> rw [o.1,o.2] <;> simp [sub_add_eq_sub_sub]

theorem coords_iff (j : Jet) (x₂ t r : ℝ) (p : Grid) :
    (|(c.coords j x₂ p).1-t| ≤ r ∧ |(c.coords j x₂ p).2| ≤ r) ↔
    (|j.longitude x₂ p.1 p.2 - (c.point t).1| ≤ r ∧ |p.2+j.z - (c.point t).2| ≤ r) := by
  let f := fun z : Grid => |z.1| ≤ r ∧ |z.2| ≤ r
  change f ((c.coords j x₂ p).1-t,(c.coords j x₂ p).2) ↔ _
  rw [c.coords_sub]
  split
  · exact and_comm
  · rfl

theorem coords_segment_iff (e : Segment h) (t r : ℝ) (p : Grid) :
    (‖(c.coords e.k e.x₂ p).1-t‖ ≤ r ∧ ‖(c.coords e.k e.x₂ p).2‖ ≤ r) ↔
    (|e.gridX p.1 (p.2+e.k.z) - (c.point t).1| ≤ r ∧ |p.2+e.k.z - (c.point t).2| ≤ r) := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Segment.gridX,add_sub_cancel_right]
  exact c.coords_iff _ _ _ _ _

end Thomson.Competitor.Cylinder.CommonSide

