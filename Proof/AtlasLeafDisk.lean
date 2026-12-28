module

public import AtlasLeafNeighbor

@[expose] public section

/-!
# One reference chart for the entire retained grid disk

Every leaf meeting the disk has an extended chart on the whole disk
related to the center chart by one fixed lattice translation. There
is at most one such leaf other than the chosen center leaf. The
clearance inequalities are tested at the center only.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.DyadicLevel
open Planar DyadicSquare Blend Real

variable {A : DyadicLevel} {i j k : A.Node} {v : Bool} {p z : Grid} {ℓ : ℝ}

def Meets (A : DyadicLevel) (j : A.Node) (p : Grid) (ℓ : ℝ) : Prop :=
  ∃ z : Grid, z ∈ (A.tile j).box ∧ dist z p ≤ ℓ/128

theorem successor_unique (e : A.Adj i j v) (f : A.Adj i k v) : j = k := by
  have h : Adjacent (A.tile i) (A.tile j) A.s v := e
  have g : Adjacent (A.tile i) (A.tile k) A.s v := f
  have normal := h.normal.symm.trans g.normal
  have along := h.along.symm.trans g.along
  apply Subtype.ext
  cases v
  · exact center_injective (a := A.root) (j.property.trans k.property.symm) along normal
  · exact center_injective (a := A.root) (j.property.trans k.property.symm) normal along

namespace Clear

theorem margin (clear : A.Clear p ℓ) (deep : 10*A.γ ≤ ℓ)
    (cap : ℓ ≤ √A.h) (center : p ∈ (A.tile i).box) (meet : A.Meets j p ℓ)
    (ne : i ≠ j) :
    ∃ v : Bool, (3*A.L < wall (A.tile i) A.s (!v) p ∧
      wall (A.tile i) A.s (!v) p < A.s-3*A.L) ∧
      ((A.Adj i j v ∧ A.s-ℓ/128 ≤ wall (A.tile i) A.s v p) ∨
        (A.Adj j i v ∧ wall (A.tile i) A.s v p ≤ ℓ/128)) := by
  obtain ⟨z,other,close⟩ := meet
  obtain ⟨v,adj⟩ := (clear.neighbor deep cap center other close).resolve_left ne
  refine ⟨v,clear.interior deep center other close adj,?_⟩
  have bound := (wall_dist (A.tile i) A.s v z p).trans close
  rcases adj with e|e
  · exact Or.inl ⟨e,by linarith only [abs_le.mp bound,e.normal z,(walls other v).1]⟩
  · exact Or.inr ⟨e,by linarith only [abs_le.mp bound,e.normal z,(walls other v).2]⟩

theorem unique_other (clear : A.Clear p ℓ) (deep : 10*A.γ ≤ ℓ)
    (cap : ℓ ≤ √A.h) (center : p ∈ (A.tile i).box)
    (first : A.Meets j p ℓ) (second : A.Meets k p ℓ)
    (one : i ≠ j) (two : i ≠ k) : j = k := by
  obtain ⟨v,space,a⟩ := clear.margin deep cap center first one
  obtain ⟨w,_,b⟩ := clear.margin deep cap center second two
  have short : ℓ/128 < A.L := by unfold L; linarith only [cap,sqrt_pos_of_pos A.pos]
  have eq : w = v := by
    by_contra ne
    have same : w = !v := by
      cases w <;> cases v <;> first | rfl | exact False.elim (ne rfl)
    rw [same] at b
    rcases b with h|h <;> linarith only [space,h.2,short,A.taper]
  subst w
  rcases a with ⟨e,u⟩|⟨e,u⟩ <;> rcases b with ⟨f,t⟩|⟨f,t⟩
  · exact successor_unique e f
  · linarith only [u,t,short,A.ends,A.taper]
  · linarith only [u,t,short,A.ends,A.taper]
  · exact predecessor_unique e f

private theorem neg_period (b : Index) : node (-b) = -node b := by
  apply Prod.ext <;> simp [node,site] <;> ring

theorem transfer (clear : A.Clear p ℓ) (deep : 10*A.γ ≤ ℓ)
    (cap : ℓ ≤ √A.h) (center : p ∈ (A.tile i).box) (meet : A.Meets j p ℓ) :
    ∃ b : Index, ∀ z : Grid, dist z p ≤ ℓ/128 →
      z ∈ (A.chart i).patch.source ∧ z ∈ (A.chart j).patch.source ∧
      (A.chart j).patch.forward z =
        (A.chart i).patch.forward z + A.h • node b := by
  obtain ⟨z,other,close⟩ := meet
  rcases clear.neighbor deep cap center other close with rfl|⟨v,e|e⟩
  · refine ⟨(0,0),?_⟩
    intro x hx
    have inside := (clear.derivatives deep cap center hx).1
    exact ⟨inside,inside,by rw [show node (0,0) = 0 by simp [node,site],smul_zero,add_zero]⟩
  · have hit := e.crossing (Or.inl ⟨center,other⟩) close
    exact clear.transition deep e hit.1 hit.2.1 hit.2.2
  · have hit := e.crossing (Or.inr ⟨center,other⟩) close
    obtain ⟨b,agree⟩ := clear.transition deep e hit.1 hit.2.1 hit.2.2
    refine ⟨-b,?_⟩
    intro x hx
    obtain ⟨jbox,ibox,eq⟩ := agree x hx
    exact ⟨ibox,jbox,by rw [eq,neg_period,smul_neg,add_neg_cancel_right]⟩

/-- Existence and consistency of a single chart, with derivative
estimates on its mixed potential throughout the disk. -/
theorem reference (clear : A.Clear p ℓ) (deep : 10*A.γ ≤ ℓ)
    (cap : ℓ ≤ √A.h) (inside : p ∈ A.root.box) :
    ∃ i : A.Node, p ∈ (A.tile i).box ∧
      (∀ z : Grid, dist z p ≤ ℓ/128 →
        let F := A.chart i
        let q := F.patch.fromGrid z
        z ∈ F.patch.source ∧
        TwoScale F.H q edgeCost A.h A.L (ℓ/8)) ∧
      ∀ j : A.Node, A.Meets j p ℓ → ∃ b : Index, ∀ z : Grid, dist z p ≤ ℓ/128 →
        z ∈ (A.chart j).patch.source ∧
        (A.chart j).patch.forward z = (A.chart i).patch.forward z + A.h • node b := by
  obtain ⟨i,center⟩ := A.cover inside
  refine ⟨i,center,?_,?_⟩
  · intro z close
    have box := (clear.derivatives deep cap center close).1
    exact ⟨box,(A.chart i).disk_scale deep (clear.chart i) box close⟩
  intro j meet
  obtain ⟨b,agree⟩ := clear.transfer deep cap center meet
  exact ⟨b,fun z hz => (agree z hz).2⟩

end Clear
end Thomson.Competitor.Cylinder.DyadicLevel
