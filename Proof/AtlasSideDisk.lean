module

public import AtlasSideTranslation

@[expose] public section

/-!
# A fixed period on the whole retained grid disk

All distances in this file are in the sup metric on longitude and height.
The test point t on the side fixes a single index. The comparison is
made on the unmodified grid after allowing for the longitudinal correction.
It applies also to a sum of leaf corrections when the other summands
vanish locally on the relevant disk.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.CommonSide.Pieces
open Planar Blend Filter Topology

variable {P Q : DyadicSquare} {s w h L γ ρ δ t : ℝ}
    {c : CommonSide P Q s} {d : Subdivision s w} {hp : P.Regular} {hq : Q.Regular}
    (b : Pieces c d hp hq h)

include b in
theorem width_side : w ≤ s := by
  have top := (d.bounds b.width 0).2.2
  rw [Subdivision.finish,d.initial,zero_add] at top
  exact d.bot.trans top

theorem period_bound {j : ℕ} (hj : j < d.count) : |(b.period j).1| ≤ 3/40000 := by
  obtain ⟨_,rnd⟩ := b.rounded j hj
  exact (b.segment j).period_first b.pos rnd

theorem choose_plateau (hL : 0 < L) (hg : 0 < γ)
    (thin : δ < w/8) (left : 2*L+δ < t) (right : t < s-2*L-δ)
    (away : ∀ i < d.count-1, δ+max δ γ ≤ |t-d.finish i|) :
    ∃ j < d.count, ∀ p : Grid, |(c.coords hq.jet Q.x p).1-t| ≤ δ →
      |(c.coords hq.jet Q.x p).2| ≤ δ → b.blend L γ =ᶠ[𝓝 p] b.H j :=
  edge_one_piece d (c.coords_smooth _ _).continuous b.width hL hg thin left right away

private theorem center_close {x y a : ℝ}
    (thin : δ < w/8) (width : w ≤ s)
    (hxy : |x-y| ≤ δ) (ha : |y-a| ≤ s/2) : |x-a| ≤ s :=
  (abs_sub_le _ y _).trans (by linarith only [hxy,ha,thin,width,abs_nonneg (y-a)])

/-- The local equality hypothesis permits later summation of disjoint edge
corrections. For the single-edge construction it is equality by definition. -/
theorem agreement_of_local (F : Potential (1/10000))
    (size : P.side = s)
    (hL : 0 < L) (hg : 0 < γ) (hr : 0 ≤ ρ)
    (move : ρ+edgeCost*h ≤ δ) (thin : δ < w/8)
    (left : 2*L+δ < t) (right : t < s-2*L-δ)
    (away : ∀ i < d.count-1, δ+max δ γ ≤ |t-d.finish i|)
    (gradient : ∀ p : Grid, |p.1| ≤ 1/10000 → |p.2| ≤ 1/10000 →
      |F.correction.X p.1 p.2| ≤ edgeCost*h)
    (same : ∀ p : Grid, |p.1| ≤ 1/10000 → |p.2| ≤ 1/10000 →
      |(c.coords hq.jet Q.x p).1-t| ≤ δ → |(c.coords hq.jet Q.x p).2| ≤ δ →
      F.H =ᶠ[𝓝 p] b.blend L γ) :
    ∃ j < d.count, ∀ z : Grid, dist z (c.point t) ≤ ρ →
      z ∈ (F.patch Q.x hq.range le_rfl).source ∧
      (F.patch Q.x hq.range le_rfl).forward z =
        hp.jet.forward P.x (z.1,z.2-hp.jet.z) + b.period j := by
  obtain ⟨j,hj,flat⟩ := b.choose_plateau hL hg thin left right away
  refine ⟨j,hj,?_⟩
  intro z close
  have le : ρ ≤ δ := (le_add_of_nonneg_right (mul_pos edgeCost_pos b.pos).le).trans move
  have side := c.onSide t (by linarith only [left,hr,le,hL]) (by linarith only [right,hr,le,hL])
  have xq : |(c.point t).1 - Q.x| ≤ s/2 := (side.2.1).trans_eq (congrArg (fun x : ℝ => x/2) b.side)
  have yq : |(c.point t).2 - hq.jet.z| ≤ s/2 := (side.2.2).trans_eq (congrArg (fun x : ℝ => x/2) b.side)
  have yp : |(c.point t).2 - hp.jet.z| ≤ s/2 := (side.1.2).trans_eq (congrArg (fun x : ℝ => x/2) size)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at close
  have dx := center_close thin b.width_side (close.1.trans le) xq
  have dy := center_close thin b.width_side (close.2.trans le) yq
  have other := center_close thin b.width_side (close.2.trans le) yp
  let m := F.patch Q.x hq.range le_rfl
  have inside : z ∈ m.source :=
    F.correction.source_inner Q.x hq.range F.pos le_rfl
      (by linarith only [dx,b.tiny]) (by linarith only [dy,b.tiny])
  refine ⟨inside,?_⟩
  let p := m.fromGrid z
  obtain ⟨box,grid⟩ := m.fromGrid_spec inside
  have hu : |p.1| ≤ 1/10000 := box.1.le
  have hy : |p.2| ≤ 1/10000 := box.2.le
  have x : hq.jet.longitude Q.x p.1 p.2 + F.correction.X p.1 p.2 = z.1 :=
    congrArg Prod.fst grid
  have y : p.2 + hq.jet.z = z.2 := congrArg Prod.snd grid
  have x' : |hq.jet.longitude Q.x p.1 p.2 - (c.point t).1| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith only [x,move,abs_le.mp close.1,abs_le.mp (gradient p hu hy)]
  have y' : |p.2 + hq.jet.z - (c.point t).2| ≤ δ := by rw [y]; exact close.2.trans le
  obtain ⟨along,normal⟩ := (c.coords_iff hq.jet Q.x t δ p).mpr ⟨x',y'⟩
  have shift : F.ShiftedAt hp.jet hq.jet P.x Q.x (b.period j) (b.constant j) p := by
    refine ((same p hu hy along normal).trans (flat p along normal)).trans ?_
    exact Eventually.of_forall (b.H_formula j)
  have xp := center_close thin b.width_side x' xq
  have yp' : |p.2| ≤ s := by rw [← y] at dy; simpa using dy
  have u := hq.range.centered_longitude hu hy xp yp'
  apply shift.forward hp.range hq.range le_rfl box grid
  · refine (abs_sub _ _).trans ?_
    linarith only [b.period_bound hj,b.tiny,u]
  · linarith only [other,b.tiny]

theorem agreement_disk (size : P.side = s)
    (large : w ≤ L) (hg : 0 < γ) (gs : γ ≤ w/4) (budget : 4*edgeCost*h ≤ γ)
    (hr : 0 ≤ ρ) (move : ρ+edgeCost*h ≤ δ) (thin : δ < w/8)
    (left : 2*L+δ < t) (right : t < s-2*L-δ)
    (away : ∀ i < d.count-1, δ+max δ γ ≤ |t-d.finish i|) :
    let m := (b.potential large hg gs budget).patch Q.x hq.range le_rfl
    ∃ j < d.count, ∀ z : Grid, dist z (c.point t) ≤ ρ →
      z ∈ m.source ∧ m.forward z =
        hp.jet.forward P.x (z.1,z.2-hp.jet.z) + b.period j := by
  apply b.agreement_of_local (b.potential large hg gs budget) size (b.width.trans_le large)
    hg hr move thin left right away
  · intro p hu hy
    exact ((b.potential large hg gs budget).gradient p).1.trans
      ((b.uniform large hg gs hu hy).gradient hg)
  · exact fun _ _ _ _ _ => EventuallyEq.rfl

/-- If the disk of radius ℓ/128 meets the side at t, the usual clearance
bounds ensure agreement on the entire disk about the original center. -/
theorem agreement_depth (size : P.side = s)
    (large : w ≤ L) (hg : 0 < γ) (gs : γ ≤ w/4) (budget : 16*edgeCost*h ≤ γ)
    {ℓ : ℝ} (deep : 10*γ ≤ ℓ) (seam : ℓ ≤ w + 4*(ℓ/128))
    (left : 3*L ≤ t) (right : t ≤ s-3*L)
    (tips : ∀ i < d.count-1, ℓ ≤ 4*(ℓ/128+|t-d.finish i|))
    {p : Grid} (hit : dist p (c.point t) ≤ ℓ/128) :
    let m := (b.potential large hg gs (by linarith only [hg,budget])).patch Q.x hq.range le_rfl
    ∃ j < d.count, ∀ z : Grid, dist z p ≤ ℓ/128 →
      z ∈ m.source ∧ m.forward z =
        hp.jet.forward P.x (z.1,z.2-hp.jet.z) + b.period j := by
  have weak : 4*edgeCost*h ≤ γ := by linarith only [hg,budget]
  have pos : 0 < ℓ := by linarith only [deep,hg]
  have thin : ℓ/32 < w/8 := by linarith only [seam,pos]
  have away : ∀ i < d.count-1, ℓ/32+max (ℓ/32) γ ≤ |t-d.finish i| := by
    intro i hi
    rw [←le_sub_iff_add_le', max_le_iff]
    constructor <;> linarith only [tips i hi,deep,pos]
  obtain ⟨j,hj,agree⟩ := b.agreement_disk size large hg gs weak (ρ := ℓ/64)
    (by positivity) (by linarith only [deep,budget,pos]) thin
    (by linarith only [left,large,thin,pos]) (by linarith only [right,large,thin,pos]) away
  refine ⟨j,hj,?_⟩
  intro z hz
  exact agree z ((dist_triangle z p (c.point t)).trans (by linarith only [hz,hit]))

end Thomson.Competitor.Cylinder.CommonSide.Pieces

