module

public import AtlasChainBound
public import AtlasOrientationCommon
public import AtlasPotential

@[expose] public section

/-!
# A single physical edge gives a smooth scalar correction

The constants do not depend on the grid size or the number of intervals.
Using the regularizing coordinate as the scale bounds the Hessian on
the closed mixed square. Away from tips one can use any larger admissible
scale in the stronger estimates.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder

namespace Blend

variable {F : Grid → ℝ} {p : Grid} {A h w r : ℝ}

theorem TwoScale.gradient (f : TwoScale F p A h w r) (hr : 0 < r) :
    ‖iteratedFDeriv ℝ 1 F p‖ ≤ A*h := by
  simpa only [pow_one,mul_div_cancel_right₀ _ hr.ne'] using f.bound 1 le_rfl (by decide)

theorem TwoScale.hessian (f : TwoScale F p A h w r) (hr : 0 < r) :
    ‖iteratedFDeriv ℝ 2 F p‖ ≤ A*h/r := by
  refine (f.bound 2 (by decide) (by decide)).trans_eq ?_
  field_simp

theorem TwoScale.third (f : TwoScale F p A h w r) (hr : 0 < r) :
    ‖iteratedFDeriv ℝ 3 F p‖ ≤ A*h/r^2 := by
  refine (f.bound 3 (by decide) le_rfl).trans_eq ?_
  field_simp

theorem TwoScale.small (f : TwoScale F p A h w r) (hr : 0 < r)
    (budget : 4*A*h ≤ r) : ‖iteratedFDeriv ℝ 2 F p‖ ≤ 1/4 :=
  (f.hessian hr).trans ((div_le_iff₀ hr).mpr (by linarith only [budget]))

def edgeCost := (edge_bound 40 (by norm_num)).choose

theorem edgeCost_pos : 0 < edgeCost := (edge_bound 40 (by norm_num)).choose_spec.1

variable {s L γ : ℝ} {V : Grid → Grid} {H : ℕ → Grid → ℝ}

theorem edgeScale (d : Subdivision s w)
    (hw : 0 < w) (ws : w ≤ 1) (large : w ≤ L) (hh : 0 ≤ h)
    (hg : 0 < γ) (gs : γ ≤ w/4) (hv : CoordBounds V p 40)
    (sm : ∀ j, ContDiff ℝ 3 (H j))
    (data : |(V p).2| ≤ w/4 → L ≤ (V p).1 → (V p).1 ≤ s-L → LocalData d γ V H p h)
    (hr : 0 < r) (le : r ≤ w) (radii : ∀ j < d.count-1, r ≤ tipRadius (d.finish j) γ (V p)) :
    TwoScale (edge d L γ V H) p edgeCost h w r :=
  (edge_bound 40 (by norm_num)).choose_spec.2 d hw ws large hh hg gs hv sm data hr le radii

theorem edgeHessian (d : Subdivision s w)
    (hw : 0 < w) (ws : w ≤ 1) (large : w ≤ L) (hh : 0 ≤ h)
    (hg : 0 < γ) (gs : γ ≤ w/4) (budget : 4*edgeCost*h ≤ γ)
    (hv : CoordBounds V p 40) (sm : ∀ j, ContDiff ℝ 3 (H j))
    (data : |(V p).2| ≤ w/4 → L ≤ (V p).1 → (V p).1 ≤ s-L → LocalData d γ V H p h) :
    ‖iteratedFDeriv ℝ 2 (edge d L γ V H) p‖ ≤ 1/4 :=
  (edgeScale d hw ws large hh hg gs hv sm data hg (by linarith only [hw,gs])
    (fun j _ => tip_lower _ γ _)).small hg budget

end Blend

namespace CommonSide
open Blend

variable {P Q : DyadicSquare} {H : ℕ → Grid → ℝ} {s w L γ h R : ℝ}
    (c : CommonSide P Q s) (d : Subdivision s w)

theorem physical_support (hq : Q.Regular) (size : Q.side = s)
    (hw : 0 < w) (hL : 0 < L) {p : Grid}
    (active : edge d L γ (c.coords hq.jet Q.x) H p ≠ 0) :
    |hq.jet.longitude Q.x p.1 p.2 - Q.x| ≤ s ∧ |p.2| ≤ s := by
  obtain ⟨normal,lo,hi⟩ := edge_support d hw hL active
  let t := (c.coords hq.jet Q.x p).1
  have lt : L < t := lo
  have gt : t < s-L := hi
  have sw : w ≤ s := by linarith only [lt,gt,hw,d.bot,d.top,(d.bounds hw 0).2.2,
    d.initial,show d.finish 0 = d.start 0 + d.len from rfl]
  have point := (c.onSide t (hL.trans lt).le (by linarith only [hL,gt])).2
  obtain ⟨x,y⟩ := (c.coords_iff hq.jet Q.x t (w/4) p).mp
    ⟨by unfold t; rw [sub_self,abs_zero]; positivity,normal.le⟩
  change |(c.point t).1-Q.x| ≤ Q.side/2 ∧ |(c.point t).2-Q.y| ≤ Q.side/2 at point
  change |p.2+Q.y-(c.point t).2| ≤ _ at y
  constructor
  · refine (abs_sub_le _ (c.point t).1 _).trans ?_
    linarith only [x,point.1,size,sw,hw]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp y,abs_le.mp point.2,size,sw,hw]

/-- Instantiate the scalar correction on one edge. The geometric data
are required only inside the closed support rectangle. -/
def edgePotential (hq : Q.Regular) (size : Q.side = s)
    (hr : 0 < R) (rs : R ≤ 1/10000) (margin : 14*s < R)
    (hw : 0 < w) (ws : w ≤ 1) (large : w ≤ L) (hh : 0 ≤ h)
    (hg : 0 < γ) (gs : γ ≤ w/4) (budget : 4*edgeCost*h ≤ γ)
    (sm : ∀ j, ContDiff ℝ 3 (H j))
    (data : ∀ p : Grid, |p.1| ≤ R → |p.2| ≤ R →
      let V := c.coords hq.jet Q.x
      |(V p).2| ≤ w/4 → L ≤ (V p).1 → (V p).1 ≤ s-L → LocalData d γ V H p h) :
    Potential R :=
  Potential.ofGrid (edge d L γ (c.coords hq.jet Q.x) H)
    (edge_smooth d (c.coords_smooth _ _) hg sm L) hr
    (fun u Y hu hy => edgeHessian d hw ws large hh hg gs budget
      (c.coords_bound hq.range Q.x (hu.trans rs) (hy.trans rs)) sm (data (u,Y) hu hy))
    Q.x hq.range rs margin
    (fun _ _ _ _ active => c.physical_support d hq size hw (hw.trans_le large) active)

end CommonSide
end Thomson.Competitor.Cylinder

