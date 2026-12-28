module

public import AtlasLeafMatch

@[expose] public section

/-!
# Grid clearance and lattice transitions

The clearances are measured at the disk center. They include the
offset seam, the unshifted tips, and the two end cuts. The bound with
factor four is the one needed from the metric comparison.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Blend Planar

variable {Q : DyadicSquare} {hq : Q.Regular} {s L h γ ℓ t : ℝ} {v : Bool} {p : Grid}

theorem CommonSide.dist_point {P : DyadicSquare} (c : CommonSide P Q s) (x y : ℝ) :
    dist (c.point x) (c.point y) = |x-y| := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  rcases c.straight y x with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,abs_zero,max_eq_left (abs_nonneg _)]
  · rw [a,b,abs_zero,max_eq_right (abs_nonneg _)]

namespace Inlet

variable (a : Inlet Q hq s L h γ v)

structure Clear (p : Grid) (ℓ : ℝ) : Prop where
  seam : ∀ t, 0 ≤ t → t ≤ s → ℓ ≤ a.w + 4*dist p (a.c.point t)
  tips : ∀ i < a.d.count-1, ℓ ≤ 4*dist p (a.c.point (a.d.finish i))

def EndClear (p : Grid) (ℓ : ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ s → (t ≤ 3*L ∨ s-3*L ≤ t) → ℓ ≤ 4*dist p (a.c.point t)

theorem disk {F : LeafChart Q hq s L h γ}
    (present : F.side v = some a) (G : LeafChart a.P a.hp s L h γ)
    (deep : 10*γ ≤ ℓ) (clear : a.Clear p ℓ) (ends : a.EndClear p ℓ)
    (lo : 0 ≤ t) (hi : t ≤ s) (hit : dist p (a.c.point t) ≤ ℓ/128) :
    ∃ j < a.d.count, ∀ z : Grid, dist z p ≤ ℓ/128 →
      z ∈ G.patch.source ∧ z ∈ F.patch.source ∧
      F.patch.forward z = G.patch.forward z + a.b.period j := by
  have pos : 0 < ℓ := by linarith only [deep,F.regPos]
  have left : 3*L < t := by
    by_contra! small
    linarith only [ends t lo hi (.inl small),hit,pos]
  have right : t < s-3*L := by
    by_contra! big
    linarith only [ends t lo hi (.inr big),hit,pos]
  have thin : ℓ/32 < a.w/8 := by linarith only [clear.seam t lo hi,hit,pos]
  have away : ∀ i < a.d.count-1, ℓ/32+max (ℓ/32) γ ≤ |t-a.d.finish i| := by
    intro i iok
    have bound := dist_triangle p (a.c.point t) (a.c.point (a.d.finish i))
    rw [a.c.dist_point] at bound
    rw [←le_sub_iff_add_le',max_le_iff]
    constructor <;> linarith only [bound,hit,pos,deep,clear.tips i iok]
  obtain ⟨j,hj,agree⟩ := a.agreement present G (ρ := ℓ/64)
    (by positivity) (by linarith only [deep,F.budget,pos]) thin
    (by linarith only [left,a.large,thin,pos]) (by linarith only [right,a.large,thin,pos]) away
  exact ⟨j,hj,fun z close => agree z
    ((dist_triangle z p (a.c.point t)).trans (by linarith only [close,hit]))⟩

theorem period_disk {F : LeafChart Q hq s L h γ}
    (present : F.side v = some a) (G : LeafChart a.P a.hp s L h γ)
    (deep : 10*γ ≤ ℓ) (clear : a.Clear p ℓ) (ends : a.EndClear p ℓ)
    (lo : 0 ≤ t) (hi : t ≤ s) (hit : dist p (a.c.point t) ≤ ℓ/128) :
    ∃ i : Index, ∀ z : Grid, dist z p ≤ ℓ/128 →
      z ∈ G.patch.source ∧ z ∈ F.patch.source ∧
      F.patch.forward z = G.patch.forward z + h • node i := by
  obtain ⟨j,_,agree⟩ := a.disk present G deep clear ends lo hi hit
  exact ⟨a.b.pick j,agree⟩

end Inlet
end Thomson.Competitor.Cylinder
