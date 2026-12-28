module

public import AtlasSegmentPiece

@[expose] public section

/-!
# Choosing all pieces of an actual common side

Each interval uses the same two regular jets. The lattice choices and
additive constants are selected simultaneously. All subsequent estimates
refer to those choices independently of the evaluation point.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.CommonSide
open Planar Blend

variable {P Q : DyadicSquare} {s w h γ : ℝ}

structure Pieces (c : CommonSide P Q s) (d : Subdivision s w)
    (hp : P.Regular) (hq : Q.Regular) (h : ℝ) where
  pos : 0 < h
  width : 0 < w
  sq : w^2 ≤ h
  side : Q.side = s
  tiny : s ≤ 1/2000000
  segment : ℕ → Segment h
  first : ∀ i, (segment i).j = hp.jet
  second : ∀ i, (segment i).k = hq.jet
  x₁ : ∀ i, (segment i).x₁ = P.x
  x₂ : ∀ i, (segment i).x₂ = Q.x
  left : ∀ i, (segment i).left = c.point (d.start i)
  right : ∀ i, (segment i).right = c.point (d.finish i)
  length : ∀ i, (segment i).w = d.len
  pick : ℕ → Index
  constant : ℕ → ℝ
  rounded : ∀ i < d.count, ∃ b : Bool, Rounded h ((segment i).chord.aim h b) (pick i)
  strip : ∀ i < d.count, (segment i).chord.StripBound (h • node (pick i))
    (constant i) h (2*w) sideCost
  matched : ∀ i, i+1 < d.count →
    (segment i).primitive (h • node (pick i)) (segment i).right + constant i =
      (segment (i+1)).primitive (h • node (pick (i+1))) (segment (i+1)).left + constant (i+1)

def dyadicPieces (a : DyadicSquare) (u v : DyadicSquare.Path)
    (c : CommonSide (a.leaf u) (a.leaf v) s) (d : Subdivision s w)
    (hp : (a.leaf u).Regular) (hq : (a.leaf v).Regular)
    (lp : (a.leaf u).side = s) (lq : (a.leaf v).side = s)
    (hs : s ≤ 1/2000000) (hh : 0 < h) (mesh : h ≤ s^4)
    (small : 2000*(1+Chord.size)^2*h ≤ 1)
    (scale : w = h/a.side^2) : Pieces c d hp hq h := by
  have ps : 0 < s := lq ▸ (a.leaf v).pos
  have pa := a.pos
  have hw : 0 < w := by rw [scale]; positivity
  have short : h ≤ 1/100000000000 := by
    linarith only [mesh,pow_le_pow_left₀ ps.le hs 4]
  have ha : h ≤ a.side^4 :=
    mesh.trans (pow_le_pow_left₀ ps.le (by rw [←lp]; exact a.side_le u) 4)
  have sq : w^2 ≤ h := by
    rw [scale,div_pow,←pow_mul,show (2:ℕ)*2 = 4 by decide,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ha hh.le]
  have pos := hw.trans_le d.bot
  have cost : d.len^2 ≤ 4*h := by
    linarith only [pow_le_pow_left₀ pos.le d.top 2,sq]
  let E (i : ℕ) : Segment h := interval hp hq _ _ lp lq hs (c.start_mem d hw i)
    (c.end_mem d hw i) pos cost short (c.direction d i)
  have link (i : ℕ) (_ : i < d.count) : (E i).compatible (a.leaf u) (a.leaf v) :=
    interval_compatible hp hq _ _ lp lq hs (c.start_mem d hw i)
      (c.end_mem d hw i) pos cost short (c.direction d i)
  have len (i : ℕ) (_ : i < d.count) : (E i).w ≤ 2*h/a.side^2 := by
    change d.len ≤ _
    exact d.top.trans_eq (by rw [scale]; ring)
  have choose := Segment.period_control hh small a u v lp lq hs mesh E link
    (fun i _ => c.start_mem d hw i) (fun i _ => c.end_mem d hw i) len
  let pick := choose.choose
  let k := choose.choose_spec.choose
  have spec := choose.choose_spec.choose_spec
  refine ⟨hh,hw,sq,lq,hs,E,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,pick,k,spec.1,?_,spec.2.2⟩
  intro i hi
  rw [show 2*w = 2*h/a.side^2 by rw [scale]; ring]
  exact spec.2.1 i hi

namespace Pieces
variable {c : CommonSide P Q s} {d : Subdivision s w} {hp : P.Regular} {hq : Q.Regular}
    (b : Pieces c d hp hq h) {p : Grid}

def period (i : ℕ) := h • node (b.pick i)
def H (i : ℕ) := (b.segment i).piece (b.period i) (b.constant i)

theorem H_smooth (i : ℕ) : ContDiff ℝ 3 (b.H i) :=
  (b.segment i).piece_smooth _ _

theorem H_formula (i : ℕ) (p : Grid) :
    b.H i p = hp.jet.shifted P.x p.1 (p.2+hq.jet.z-hp.jet.z) (b.period i) -
      hq.jet.potential Q.x p.1 p.2 + b.constant i := by
  rw [H,Segment.piece_formula,b.first,b.second,b.x₁,b.x₂]

theorem length_le (i : ℕ) : (b.segment i).w ≤ 2*w := (b.length i).le.trans d.top

theorem join {i : ℕ} (hi : i+1 < d.count) :
    (b.segment i).right = (b.segment (i+1)).left := by
  rw [b.left,b.right,d.consecutive hi]

theorem piece_bound (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000)
    (normal : |(c.coords hq.jet Q.x p).2| ≤ w/4)
    {i : ℕ} (hi : i < d.count)
    (lo : d.start i - w/4 ≤ (c.coords hq.jet Q.x p).1)
    (top : (c.coords hq.jet Q.x p).1 ≤ d.finish i + w/4) :
    Control (b.H i) p (commonCost*h*(2*w)) (2*w) := by
  have hw := b.width
  have along : |(c.coords hq.jet Q.x p).1-d.start i| ≤ 3*w := by
    rw [Subdivision.finish] at top
    exact abs_le.mpr ⟨by linarith only [lo,hw],by linarith only [top,d.top,hw]⟩
  obtain ⟨x,y⟩ := (c.coords_iff hq.jet Q.x (d.start i) (3*w) p).mp
    ⟨along,normal.trans (by linarith only [hw])⟩
  refine Segment.piece_control b.pos hw b.sq (b.length_le i) (b.strip i hi) hu hy ?_ ?_
  · rw [b.second,b.x₂,b.left]
    exact x
  · rw [b.second,b.left]
    exact y

theorem tip_bound (hg : 0 < γ) (gs : γ ≤ w/4)
    (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000)
    (normal : |(c.coords hq.jet Q.x p).2| ≤ w/4)
    {i : ℕ} (hi : i < d.count-1) (near : |(c.coords hq.jet Q.x p).1-d.finish i| < w/4) :
    |b.H (i+1) p - b.H i p| ≤ 2*commonCost*h*tipRadius (d.finish i) γ (c.coords hq.jet Q.x p) := by
  let z := c.coords hq.jet Q.x p
  let R := tipRadius (d.finish i) γ z
  have hr : 0 < R := hg.trans_le (tip_lower _ _ _)
  have short : R ≤ 2*w := (tip_upper hg gs normal near).trans (by linarith only [b.width])
  have both : |z.1-d.finish i| ≤ R ∧ |z.2| ≤ R := by
    simp only [R,tipRadius,Prod.norm_def,Real.norm_eq_abs]
    exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _)⟩
  obtain ⟨x,y⟩ := (c.coords_iff hq.jet Q.x (d.finish i) R p).mp both
  have next : i+1 < d.count := by omega
  have same := (b.second i).trans (b.second (i+1)).symm
  have origin := (b.x₂ i).trans (b.x₂ (i+1)).symm
  refine Segment.piece_tip b.pos hr.le short (b.length_le i) (b.length_le (i+1))
    (b.strip i (Nat.lt_of_succ_lt next)) (b.strip (i+1) next) (b.join next)
    same origin (b.matched _ next) hu hy ?_ ?_
  · rw [b.second,b.x₂,b.right]
    exact x
  · rw [b.second,b.right]
    exact y

theorem localData (hg : 0 < γ) (gs : γ ≤ w/4)
    (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000)
    (normal : |(c.coords hq.jet Q.x p).2| ≤ w/4) :
    LocalData d γ (c.coords hq.jet Q.x) b.H p h :=
  ⟨fun _ hi => b.piece_bound hu hy normal hi,fun _ hi => b.tip_bound hg gs hu hy normal hi⟩

end Pieces
end Thomson.Competitor.Cylinder.CommonSide

