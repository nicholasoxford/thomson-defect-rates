module

public import AtlasChainBound
public import AtlasOrientationCommon

@[expose] public section

/-!
# Polynomial pieces on the actual mixed strip

The height variable here is relative to the second leaf's center.
A point at distance at most 3w from the left endpoint in the physical
grid is inside the full Taylor box. At a tip the right endpoint is the
left endpoint of the next interval, so the constant terms cancel there.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Segment
open Planar Blend

variable {h w r : ℝ} {p : Grid} {σ τ : Vec} {κ κ' : ℝ}
    {e f : Segment h}

def piece (e : Segment h) (σ : Vec) (κ : ℝ) :=
  e.chord.polynomial σ (e.u,e.v) κ

theorem piece_smooth (e : Segment h) (σ : Vec) (κ : ℝ) :
    ContDiff ℝ 3 (e.piece σ κ) :=
  e.chord.polynomial_smooth σ _ κ 3

theorem piece_mixed (e : Segment h) (σ : Vec) (κ : ℝ) (p : Grid) :
    e.piece σ κ p = e.mixed σ p.1 (p.2+e.k.z) + κ := by
  simp only [piece,Chord.polynomial,mixed,v,
    show p.2 - (e.y-e.k.z) = p.2+e.k.z-e.y by ring]

theorem piece_formula (e : Segment h) (σ : Vec) (κ : ℝ) (p : Grid) :
    e.piece σ κ p =
    e.j.shifted e.x₁ p.1 (p.2+e.k.z-e.j.z) σ - e.k.potential e.x₂ p.1 p.2 + κ := by
  simp only [piece,Chord.polynomial,Chord.glue,chord,y₁,v,add_sub_cancel,
    show e.y-e.j.z+(p.2-(e.y-e.k.z)) = p.2+e.k.z-e.j.z by ring]

theorem left_comparison (e : Segment h) :
    |e.lo-e.u| ≤ 6*e.w ∧ |e.left.2-e.y| ≤ e.w := by
  obtain ⟨hr,hs⟩ := e.conditions.secant
  change |e.r| ≤ 12 at hr
  change |e.s| ≤ 1 at hs
  have er := mul_le_mul_of_nonneg_left hr e.pos.le
  have es := mul_le_mul_of_nonneg_left hs e.pos.le
  rw [← abs_of_pos e.pos,← abs_mul,abs_of_pos e.pos] at er es
  obtain ⟨_,u,_,v⟩ := e.ends
  unfold Segment.v at v
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith only [u,abs_le.mp er],by linarith only [u,abs_le.mp er]⟩,
    ⟨by linarith only [v,e.pos,abs_le.mp es],by linarith only [v,e.pos,abs_le.mp es]⟩⟩

/-- Only the left endpoint is needed for the Taylor displacement. -/
theorem piece_control (hh : 0 < h) (hw : 0 < w) (sq : w^2 ≤ h)
    (len : e.w ≤ 2*w) (strip : e.chord.StripBound σ κ h (2*w) sideCost)
    (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000)
    (hx : |e.k.longitude e.x₂ p.1 p.2 - e.left.1| ≤ 3*w)
    (ht : |p.2+e.k.z - e.left.2| ≤ 3*w) :
    Control (e.piece σ κ) p (commonCost*h*(2*w)) (2*w) := by
  have lo := e.krange.solveU e.loX e.loY le_rfl
  have u : |e.lo| ≤ 28*(1/1000000) := lo.2
  have eq : e.k.longitude e.x₂ e.lo (e.left.2-e.k.z) = e.left.1 := lo.1
  have near := e.krange.mixed_shift hu (by linarith only [u] : |e.lo| ≤ 1/10000)
    hy (by linarith only [e.loY] : |e.left.2-e.k.z| ≤ 1/10000) e.x₂
  rw [eq,show p.2-(e.left.2-e.k.z) = p.2+e.k.z-e.left.2 by ring] at near
  have x : |p.1-e.u| ≤ 100*(2*w) := by
    refine (abs_sub_le _ e.lo _).trans ?_
    linarith only [near,hx,ht,e.left_comparison.1,len,hw]
  have y : |p.2-e.v| ≤ 100*(2*w) := by
    rw [v,show p.2-(e.y-e.k.z) = p.2+e.k.z-e.y by ring]
    refine (abs_sub_le _ e.left.2 _).trans ?_
    linarith only [ht,e.left_comparison.2,len,hw]
  exact polynomial_control (z := (e.u,e.v)) e.conditions strip hh (by positivity)
    (by linarith only [sq]) x y

theorem piece_tip (hh : 0 < h) (hr : 0 ≤ r) (le : r ≤ 2*w)
    (len : e.w ≤ 2*w) (len' : f.w ≤ 2*w)
    (first : e.chord.StripBound σ κ h (2*w) sideCost)
    (second : f.chord.StripBound τ κ' h (2*w) sideCost)
    (join : e.right = f.left) (same : e.k = f.k) (origin : e.x₂ = f.x₂)
    (balance : e.primitive σ e.right + κ = f.primitive τ f.left + κ')
    (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000)
    (hx : |e.k.longitude e.x₂ p.1 p.2 - e.right.1| ≤ r)
    (ht : |p.2+e.k.z-e.right.2| ≤ r) :
    |f.piece τ κ' p-e.piece σ κ p| ≤ 2*commonCost*h*r := by
  have eq : p.2+e.k.z-e.k.z = p.2 := add_sub_cancel_right _ _
  have estimate := tip_error first second len len' join same origin balance hu
    (by rw [eq]; exact hy : |p.2+e.k.z-e.k.z| ≤ 1/10000) le
    (by rw [gridX,eq]; exact hx) ht
  rw [piece_mixed,piece_mixed,← same,abs_sub_comm]
  exact estimate.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right tip_cost hh.le) hr)

end Thomson.Competitor.Cylinder.Segment

