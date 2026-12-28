module

public import AtlasWireSeam

@[expose] public section

/-!
# The spherical cuts of one complete root square

Each root boundary is kept as four arcs. Each actual shared leaf
edge contributes two short end arcs. The whole construction meets
the existing Cuts interface with constant 128 independent of level.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.DyadicLevel
open Real Set

variable {A : DyadicLevel} {n : ℕ} {p : Grid}

def endpoint (s : ℝ) (b : Bool) := if b then s else 0

def frame (A : DyadicLevel) (v b : Bool) (t : ℝ) : Grid :=
  (A.root.x-A.root.side/2+(if v then endpoint A.root.side b else t),
   A.root.y-A.root.side/2+(if v then t else endpoint A.root.side b))

theorem frame_wall (A : DyadicLevel) (v b : Bool) (t : ℝ) :
    wall A.root A.root.side v (A.frame v b t) = endpoint A.root.side b ∧
    wall A.root A.root.side (!v) (A.frame v b t) = t := by
  cases v <;> simp only [wall,frame,ite_true,Bool.false_eq_true,ite_false,
    Bool.not_false,Bool.not_true] <;> constructor <;> ring

theorem frame_inside (A : DyadicLevel) (v b : Bool) {t : ℝ}
    (ht : t ∈ Icc 0 A.root.side) : A.frame v b t ∈ A.root.box := by
  change |(A.frame v b t).1-A.root.x| ≤ _ ∧ |(A.frame v b t).2-A.root.y| ≤ _
  cases v <;> cases b <;> simp only [frame,endpoint,ite_true,Bool.false_eq_true,
    ite_false,abs_le] <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [ht.1,ht.2,A.root.pos]

theorem frame_dist (A : DyadicLevel) (v b : Bool) (t u : ℝ) :
    dist (A.frame v b t) (A.frame v b u) ≤ |t-u| := by
  rw [wall_dist_iff A.root A.root.side v,(A.frame_wall v b t).1,(A.frame_wall v b u).1,
    (A.frame_wall v b t).2,(A.frame_wall v b u).2,sub_self,abs_zero]
  exact ⟨abs_nonneg _,le_rfl⟩

namespace Projection

variable (g : Projection A n)

def border : Network.Batch (Bool × Bool) A.root.side where
  pos := A.root.pos.le
  path i t := g.map (A.frame i.1 i.2 t)
  speed i t ht u hu :=
    (g.speed _ (A.frame_inside i.1 i.2 ht) _ (A.frame_inside i.1 i.2 hu)).trans
      (mul_le_mul_of_nonneg_left (A.frame_dist i.1 i.2 t u) (by norm_num))

def initial : Network n := Network.pair (g.border.network g.size) (g.ends.network g.size)

theorem frame_mem (v b : Bool) {t : ℝ} (ht : t ∈ Icc 0 A.root.side) :
    g.map (A.frame v b t) ∈ g.initial.near 0 :=
  Network.pair_left _ _ (g.border.contains g.size (v,b) t ht)

theorem end_mem (a : A.Wire) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ A.s)
    (edge : t ≤ 3*A.L ∨ A.s-3*A.L ≤ t) :
    g.map (a.point t) ∈ g.initial.near 0 := by
  apply Network.pair_right
  rcases edge with u|u
  · exact g.ends.contains g.size (a,false) t ⟨lo,u⟩
  · have h := g.ends.contains g.size (a,true) (A.s-t)
      ⟨by linarith only [hi],by linarith only [u]⟩
    simpa only [ends,terminal,ite_true,sub_sub_cancel] using h

theorem count_initial : (g.initial.count:ℝ) ≤ 128*√(radius n) := by
  rw [initial,Network.pair_count]
  change (Fintype.card (Bool × Bool):ℝ) + (Fintype.card (A.Wire × Bool):ℝ) ≤ _
  simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [g.sqrt_large,g.fine,Wire.count A]

theorem length_initial : ∑ i, g.initial.len i ≤ 128*radius n := by
  rw [initial,Network.pair_length,Network.Batch.length,Network.Batch.length]
  simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have hr := radius_pos g.size
  have hl := A.taper
  have root : A.root.side ≤ 1 := by
    linarith only [A.regular.rotation,abs_nonneg A.root.angle]
  have card : (Fintype.card A.Wire:ℝ) ≤ 2*√(radius n) := by
    linarith only [Wire.count A,g.fine]
  have ends : (Fintype.card A.Wire:ℝ)*A.L ≤ 4 := by
    linarith only [mul_le_mul_of_nonneg_right card hl.le,g.taper_length]
  linarith only [mul_le_mul_of_nonneg_left root hr.le,mul_le_mul_of_nonneg_left ends hr.le,hr]

def cuts : Cuts n A.level 128 :=
  ⟨g.size,g.large,by norm_num,g.initial,g.count_initial,g.length_initial,g.seam⟩

end Projection
end Thomson.Competitor.Cylinder.DyadicLevel
