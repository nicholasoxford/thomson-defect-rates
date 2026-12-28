module

public import AtlasLeafAtlas

@[expose] public section

/-!
# Geometry of the complete grid

A closed root square is covered by the leaf boxes. Each coordinate
ranges over equally spaced mesh lines and the two axes can be spliced
independently. Thus the missing fourth square in a corner argument
does not need to be postulated.
-/
noncomputable section
namespace Thomson.Competitor

namespace DyadicSquare

theorem lower_index (a : DyadicSquare) (p : Path) (v : Bool) :
    ∃ k : ℕ, (a.leaf p).axis v - (a.leaf p).side/2 =
      a.axis v - a.side/2 + k*(a.leaf p).side := by
  induction p generalizing a with
  | nil => exact ⟨0,by simp [leaf]⟩
  | cons b p ih =>
    obtain ⟨k,hk⟩ := ih (a.child b)
    have axis_eq : (a.child b).axis v = a.axis v + offset a.side (bit b v) := by
      cases v <;> rfl
    have side : (a.child b).side = a.side/2 := rfl
    have half : (2:ℝ)^p.length * ((a.child b).leaf p).side = a.side/2 := by
      rw [leaf_side,side,mul_div_cancel₀ _ (by positivity)]
    rw [axis_eq,side,offset] at hk
    rw [leaf]
    cases h : bit b v
    · simp only [h,Bool.false_eq_true,ite_false] at hk
      exact ⟨k,by linarith only [hk]⟩
    · simp only [h,ite_true] at hk
      exact ⟨2^p.length+k,by push_cast; linarith only [hk,half]⟩

theorem splice (p q : Path) (len : p.length = q.length)
    (a b c : DyadicSquare) (x : c.x = a.x) (y : c.y = b.y)
    (sa : c.side = a.side) (sb : c.side = b.side) :
    ∃ r : Path, r.length = p.length ∧ (c.leaf r).x = (a.leaf p).x ∧
      (c.leaf r).y = (b.leaf q).y := by
  induction p generalizing q a b c with
  | nil =>
    cases q with
    | nil => exact ⟨[],rfl,x,y⟩
    | cons _ _ => simp at len
  | cons i p ih =>
    cases q with
    | nil => simp at len
    | cons j q =>
      let b' := (i.1,j.2)
      obtain ⟨r,hr,e,f⟩ := ih q (by simpa using len) (a.child i) (b.child j) (c.child b')
        (by simp only [child,b',x,sa]) (by simp only [child,b',y,sb])
        (by simp only [child,sa]) (by simp only [child,sb])
      exact ⟨b' :: r,by simp [hr],e,f⟩

private theorem half_choice {t x s : ℝ} (inside : |t-x| ≤ s/2) :
    ∃ b : Bool, |t-(x+offset s b)| ≤ (s/2)/2 := by
  rcases le_total x t with h|h
  · exact ⟨true,by simp only [offset,ite_true,abs_le]
                   constructor <;> linarith only [h,abs_le.mp inside]⟩
  · exact ⟨false,by simp only [offset,Bool.false_eq_true,ite_false,abs_le]
                    constructor <;> linarith only [h,abs_le.mp inside]⟩

theorem leaf_cover (a : DyadicSquare) (n : ℕ) {x : ℝ × ℝ} (inside : x ∈ a.box) :
    ∃ p : Path, p.length = n ∧ x ∈ (a.leaf p).box := by
  induction n generalizing a with
  | zero => exact ⟨[],rfl,inside⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := half_choice inside.1
    obtain ⟨j,hj⟩ := half_choice inside.2
    obtain ⟨p,hp,e⟩ := ih (a.child (i,j)) ⟨hi,hj⟩
    exact ⟨(i,j) :: p,by simp [hp],e⟩

end DyadicSquare

namespace Cylinder.DyadicLevel
open DyadicSquare

variable (A : DyadicLevel)

theorem cover {p : Grid} (inside : p ∈ A.root.box) : ∃ i : A.Node, p ∈ (A.tile i).box := by
  obtain ⟨q,hq,x⟩ := A.root.leaf_cover A.level inside
  exact ⟨⟨q,hq⟩,x⟩

theorem cross (i j : A.Node) : ∃ r : A.Node,
    (A.tile r).x = (A.tile i).x ∧ (A.tile r).y = (A.tile j).y := by
  obtain ⟨r,hr,u,v⟩ := splice i.val j.val (i.property.trans j.property.symm)
    A.root A.root A.root rfl rfl rfl rfl
  exact ⟨⟨r,hr.trans i.property⟩,u,v⟩

theorem side_pos : 0 < A.s := A.size ▸ div_pos A.root.pos (by positivity)

theorem mesh_index (i j : A.Node) (v : Bool) :
    ∃ k : ℤ, (A.tile j).axis v - (A.tile i).axis v = k*A.s := by
  obtain ⟨u,hu⟩ := A.root.lower_index i.val v
  obtain ⟨r,hr⟩ := A.root.lower_index j.val v
  change (A.tile i).axis v - (A.tile i).side/2 =
    A.root.axis v - A.root.side/2 + u*(A.tile i).side at hu
  change (A.tile j).axis v - (A.tile j).side/2 =
    A.root.axis v - A.root.side/2 + r*(A.tile j).side at hr
  rw [A.tile_size] at hu hr
  exact ⟨(r:ℤ)-u,by push_cast; linarith only [hu,hr]⟩

theorem one_step (i j : A.Node) (v : Bool)
    (close : |(A.tile j).axis v - (A.tile i).axis v| < 2*A.s) :
    (A.tile i).axis v = (A.tile j).axis v ∨
    (A.tile i).axis v + A.s = (A.tile j).axis v ∨
    (A.tile j).axis v + A.s = (A.tile i).axis v := by
  obtain ⟨k,e⟩ := A.mesh_index i j v
  rw [e,abs_mul,abs_of_pos A.side_pos] at close
  have h : |k| < 2 := by exact_mod_cast (lt_of_mul_lt_mul_right close A.side_pos.le)
  have cases : k = 0 ∨ k = 1 ∨ k = -1 := by rw [abs_lt] at h; omega
  rcases cases with rfl|rfl|rfl <;> norm_num at e
  · exact Or.inl (by linarith only [e])
  · exact Or.inr (Or.inl (by linarith only [e]))
  · exact Or.inr (Or.inr (by linarith only [e]))

end Cylinder.DyadicLevel
end Thomson.Competitor
