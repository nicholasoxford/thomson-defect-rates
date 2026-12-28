module

public import AtlasEdgePieces
public import AtlasChainPotential

@[expose] public section

/-!
# A regularized potential on an arbitrary shared dyadic side

For any prescribed admissible L and γ, the chosen polynomial pieces
give a potential on the fixed mixed square. The last construction sets
the subdivision width to h/t², the end taper scale to 2√h and the tip
scale to a fixed multiple of h. It has no local polynomial, derivative
or support hypotheses.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.CommonSide
open Planar Blend Real

variable {P Q : DyadicSquare} {s w h L γ r : ℝ}
    {c : CommonSide P Q s} {d : Subdivision s w} {hp : P.Regular} {hq : Q.Regular}

namespace Pieces
variable (b : Pieces c d hp hq h)

include b in
theorem short : w ≤ 1 := by
  have le : w ≤ s := by
    have bot := d.bot
    have top := (d.bounds b.width 0).2.2
    rw [Subdivision.finish,d.initial,zero_add] at top
    exact bot.trans top
  exact le.trans (b.tiny.trans (by norm_num))

def blend (L γ : ℝ) := edge d L γ (c.coords hq.jet Q.x) b.H

theorem estimates (large : w ≤ L) (hg : 0 < γ) (gs : γ ≤ w/4)
    {p : Grid} (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000)
    (hr : 0 < r) (le : r ≤ w)
    (radii : ∀ j < d.count-1, r ≤ tipRadius (d.finish j) γ (c.coords hq.jet Q.x p)) :
    TwoScale (b.blend L γ) p edgeCost h w r :=
  edgeScale d b.width b.short large b.pos.le hg gs (c.coords_bound hq.range Q.x hu hy)
    b.H_smooth (fun normal _ _ => b.localData hg gs hu hy normal) hr le radii

theorem uniform (large : w ≤ L) (hg : 0 < γ) (gs : γ ≤ w/4)
    {p : Grid} (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000) :
    TwoScale (b.blend L γ) p edgeCost h w γ :=
  b.estimates large hg gs hu hy hg (by linarith only [gs,b.width]) (fun _ _ => tip_lower ..)

def potential (large : w ≤ L) (hg : 0 < γ) (gs : γ ≤ w/4) (budget : 4*edgeCost*h ≤ γ) :
    Potential (1/10000) :=
  c.edgePotential d hq b.side (by norm_num) le_rfl (by linarith only [b.tiny])
    b.width b.short large b.pos.le hg gs budget b.H_smooth
    (fun _ hu hy normal _ _ => b.localData hg gs hu hy normal)

theorem potential_eq (large : w ≤ L) (hg : 0 < γ) (gs : γ ≤ w/4)
    (budget : 4*edgeCost*h ≤ γ) : (b.potential large hg gs budget).H = b.blend L γ := rfl

end Pieces

def edgeFactor : ℝ := 1+16*edgeCost

theorem edgeFactor_pos : 0 < edgeFactor := by
  have e := edgeCost_pos
  unfold edgeFactor
  positivity

theorem edgeFactor_budget (hh : 0 < h) : 4*edgeCost*h ≤ edgeFactor*h := by
  exact mul_le_mul_of_nonneg_right (by unfold edgeFactor; linarith only [edgeCost_pos]) hh.le

theorem dyadic_width (a : DyadicSquare) (u : DyadicSquare.Path)
    (lp : (a.leaf u).side = s) (hs : s ≤ 1/2000000)
    (hh : 0 < h) (mesh : h ≤ s^4) :
    0 < h/a.side^2 ∧ h/a.side^2 ≤ s ∧ h/a.side^2 ≤ 2*√h := by
  have ps : 0 < s := lp ▸ (a.leaf u).pos
  have pa := a.pos
  have hw : 0 < h/a.side^2 := by positivity
  have sq : √h ≤ s^2 := (sqrt_le_iff).mpr ⟨sq_nonneg _,by rwa [←pow_mul]⟩
  have sa : s ≤ a.side := by rw [←lp]; exact a.side_le u
  have le : h/a.side^2 ≤ √h := by
    rw [div_le_iff₀ (by positivity)]
    have cmp := mul_le_mul_of_nonneg_left (sq.trans (pow_le_pow_left₀ ps.le sa 2))
      (sqrt_nonneg h)
    rwa [←pow_two,Real.sq_sqrt hh.le] at cmp
  exact ⟨hw,le.trans (sq.trans (by nlinarith only [ps,hs,mul_le_mul_of_nonneg_left hs ps.le])),
    by linarith only [le,sqrt_nonneg h]⟩

theorem dyadic_tip (a : DyadicSquare) (hh : 0 < h)
    (step : edgeFactor*a.side^2 ≤ 1/16) :
    edgeFactor*h ≤ (h/a.side^2)/16 := by
  have pa := a.pos
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right step hh.le]

/-- One complete scalar edge correction for two given descendant leaves.
No lower bound on the number of intervals is needed beyond nonemptiness. -/
def dyadicPotential (a : DyadicSquare) (u v : DyadicSquare.Path)
    (c : CommonSide (a.leaf u) (a.leaf v) s) (ha : a.Regular)
    (lp : (a.leaf u).side = s) (lq : (a.leaf v).side = s)
    (hs : s ≤ 1/2000000) (hh : 0 < h) (mesh : h ≤ s^4)
    (small : 2000*(1+Chord.size)^2*h ≤ 1) (step : edgeFactor*a.side^2 ≤ 1/16) :
    Potential (1/10000) := by
  have hw := dyadic_width a u lp hs hh mesh
  let d := Subdivision.byFloor hw.1 hw.2.1
  let b := dyadicPieces a u v c d (ha.descend u) (ha.descend v) lp lq hs hh mesh small rfl
  exact b.potential hw.2.2 (mul_pos edgeFactor_pos hh)
    (by linarith only [dyadic_tip a hh step,hw.1]) (edgeFactor_budget hh)

end Thomson.Competitor.Cylinder.CommonSide

