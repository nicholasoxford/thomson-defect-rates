module

public import AtlasLeafChart

@[expose] public section

/-!
# Exact transition on a retained seam disk

All incoming sides of both leaves may be populated. Only the summand
at the shared side survives in the upper/right chart. The lower/left
chart is the unperturbed cubic throughout the disk. A single fixed
period works simultaneously over the entire disk.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Blend Filter Topology

variable {Q : DyadicSquare} {hq : Q.Regular} {s L h γ t ρ δ : ℝ} {v : Bool}

namespace LeafChart
variable (F : LeafChart Q hq s L h γ)

theorem unchanged {z : Grid} (inside : z ∈ F.patch.source)
    (room : ∀ u : Bool, L/4 < wall Q s u (unmixed hq (F.patch.fromGrid z))) :
    F.patch.forward z = hq.jet.forward Q.x (z.1,z.2-hq.jet.z) := by
  let p := F.patch.fromGrid z
  have flat : F.potential.ShiftedAt hq.jet hq.jet Q.x Q.x 0 0 p := by
    have off : ∀ u : Bool, ¬band Q s L u (unmixed hq p) := by
      intro u active
      exact (not_lt_of_ge ((le_abs_self _).trans active.1)) (room u)
    refine (F.zero_off off).trans (Eventually.of_forall ?_)
    intro q
    simp [Jet.shifted]
  obtain ⟨box,grid⟩ := F.patch.fromGrid_spec inside
  have y : p.2+hq.jet.z = z.2 := congrArg Prod.snd grid
  have u : |p.1-(0:Grid).1| ≤ 1/10000 := by simpa using
    (show |p.1| ≤ 1/10000 from box.1.le)
  have height : |z.2-hq.jet.z| ≤ 1/10000 := by
    rw [←y,add_sub_cancel_right]
    exact box.2.le
  simpa only [add_zero, patch] using flat.forward hq.range hq.range le_rfl box grid u height

theorem unmodified_near {z x : Grid} (onBox : x ∈ Q.box)
    (clear : ∀ u : Bool, L/4+δ < wall Q s u x)
    (width : ρ ≤ s) (margin : ρ+edgeCost*h ≤ δ) (near : dist z x ≤ ρ) :
    z ∈ F.patch.source ∧ F.patch.forward z = hq.jet.forward Q.x (z.1,z.2-hq.jet.z) := by
  have close := near
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at close
  have inside : z ∈ F.patch.source := by
    apply F.contains
    · exact (abs_sub_le _ x.1 _).trans (by linarith only [close.1,onBox.1,F.size,width,Q.pos])
    · exact (abs_sub_le _ x.2 _).trans (by linarith only [close.2,onBox.2,F.size,width,Q.pos])
  refine ⟨inside,F.unchanged inside ?_⟩
  intro u
  have dd : dist (unmixed hq (F.patch.fromGrid z)) x ≤ δ :=
     (dist_triangle (unmixed hq (F.patch.fromGrid z)) z x).trans
    ((add_le_add (F.unshift inside) near).trans (by linarith only [margin]))
  have bound := (wall_dist Q s u _ _).trans dd
  linarith only [(abs_le.mp bound).1,clear u]

end LeafChart

namespace Inlet
variable (a : Inlet Q hq s L h γ v)

theorem arrive {F : LeafChart Q hq s L h γ}
    (present : F.side v = some a) (hr : 0 ≤ ρ)
    (move : ρ+edgeCost*h ≤ δ) (thin : δ < a.w/8)
    (left : 2*L+δ < t) (right : t < s-2*L-δ)
    (away : ∀ i < a.d.count-1, δ+max δ γ ≤ |t-a.d.finish i|) :
    ∃ j < a.d.count, ∀ z : Grid, dist z (a.c.point t) ≤ ρ →
      z ∈ F.patch.source ∧ F.patch.forward z =
        a.hp.jet.forward a.P.x (z.1,z.2-a.hp.jet.z) + a.b.period j := by
  apply a.b.agreement_of_local F.potential a.size F.endPos F.regPos hr move thin left right away
  · exact fun p hu hy => (F.gradient p hu hy).1
  intro p _ _ along _
  apply F.isolate_some present
  rw [a.across.coords] at along
  intro other
  linarith only [(abs_le.mp along).1,(abs_le.mp other.1).2,left,F.endPos]

theorem depart (G : LeafChart a.P a.hp s L h γ)
    (hr : 0 ≤ ρ) (move : ρ+edgeCost*h ≤ δ) (thin : δ < a.w/8)
    (left : 2*L+δ < t) (right : t < s-2*L-δ)
    {z : Grid} (near : dist z (a.c.point t) ≤ ρ) :
    z ∈ G.patch.source ∧ G.patch.forward z =
      a.hp.jet.forward a.P.x (z.1,z.2-a.hp.jet.z) := by
  have hd : ρ ≤ δ := (le_add_of_nonneg_right (mul_pos edgeCost_pos G.pos).le).trans move
  have lo : 0 ≤ t := by linarith only [left,hd,hr,G.endPos]
  have hi : t ≤ s := by linarith only [right,hd,hr,G.endPos]
  refine G.unmodified_near (a.c.onSide t lo hi).1 ?_
    (by linarith only [hd,thin,a.b.width_side,hr]) move near
  intro u
  have cases : u = v ∨ u = !v := by cases u <;> cases v <;> decide
  rcases cases with rfl|rfl
  · rw [(a.across.departure t).1]
    linarith only [left,hi,G.endPos]
  · rw [(a.across.departure t).2]
    linarith only [left,G.endPos]

theorem agreement {F : LeafChart Q hq s L h γ}
    (present : F.side v = some a) (G : LeafChart a.P a.hp s L h γ)
    (hr : 0 ≤ ρ) (move : ρ+edgeCost*h ≤ δ) (thin : δ < a.w/8)
    (left : 2*L+δ < t) (right : t < s-2*L-δ)
    (away : ∀ i < a.d.count-1, δ+max δ γ ≤ |t-a.d.finish i|) :
    ∃ j < a.d.count, ∀ z : Grid, dist z (a.c.point t) ≤ ρ →
      z ∈ G.patch.source ∧ z ∈ F.patch.source ∧
      F.patch.forward z = G.patch.forward z + a.b.period j := by
  obtain ⟨j,hj,hit⟩ := a.arrive present hr move thin left right away
  refine ⟨j,hj,?_⟩
  intro z close
  obtain ⟨u,e⟩ := a.depart G hr move thin left right close
  obtain ⟨w,d⟩ := hit z close
  exact ⟨u,w,by rw [d,e]⟩

end Inlet
end Thomson.Competitor.Cylinder
