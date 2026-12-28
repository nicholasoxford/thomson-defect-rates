module

public import AtlasInlet

@[expose] public section

/-!
# The first separating square for an actual adjacent pair

This encodes the maximal common prefix of two different paths of equal
length. Distinct paths have distinct centers. Each common edge lies on
the central dividing line of the square where the paths first diverge.
-/
noncomputable section
namespace Thomson.Competitor.DyadicSquare

def axis (a : DyadicSquare) (v : Bool) : ℝ := if v then a.x else a.y

def bit (b : Bool × Bool) (v : Bool) : Bool := if v then b.1 else b.2

variable {a : DyadicSquare} {p q : Path} {v : Bool} {s : ℝ}

structure Fork (p q : Path) where
  stem : Path
  left : Bool × Bool
  right : Bool × Bool
  first : Path
  second : Path
  differs : left ≠ right
  l : p = stem ++ left :: first
  r : q = stem ++ right :: second

theorem fork_exists (len : p.length = q.length) (ne : p ≠ q) :
    Nonempty (Fork p q) := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons b p ih =>
    cases q with
    | nil => simp at len
    | cons d q =>
      by_cases h : b = d
      · subst d
        obtain ⟨f⟩ := ih (q := q) (by simpa using len) (by simpa using ne)
        exact ⟨⟨b :: f.stem,f.left,f.right,f.first,f.second,f.differs,
          congrArg (List.cons b) f.l,congrArg (List.cons b) f.r⟩⟩
      · exact ⟨⟨[],b,d,p,q,h,rfl,rfl⟩⟩

private theorem within_child (A : DyadicSquare) (b : Bool × Bool) (r : Path) (u : Bool)
    (size : (A.leaf (b :: r)).side = s) :
    if bit b u then A.axis u+s/2 ≤ (A.leaf (b :: r)).axis u
    else (A.leaf (b :: r)).axis u+s/2 ≤ A.axis u := by
  have bound : |((A.child b).leaf r).axis u - (A.child b).axis u| ≤
      ((A.child b).side-((A.child b).leaf r).side)/2 := by
    cases u
    · exact ((A.child b).fits r).2
    · exact ((A.child b).fits r).1
  have coord : (A.child b).axis u = A.axis u + offset A.side (bit b u) := by
    cases u <;> rfl
  rw [leaf] at size ⊢
  rw [coord,show (A.child b).side = A.side/2 from rfl,size,offset] at bound
  cases h : bit b u <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at bound ⊢ <;>
    linarith only [abs_le.mp bound]

namespace Fork
variable (f : Fork p q) (a : DyadicSquare)

def common := a.leaf f.stem

theorem paths :
    (f.common a).leaf (f.left :: f.first) = a.leaf p ∧
    (f.common a).leaf (f.right :: f.second) = a.leaf q := by
  unfold common
  rw [←leaf_append,←leaf_append,←f.l,←f.r]
  exact ⟨rfl,rfl⟩

theorem depth : f.stem.length < p.length := by
  have e := congrArg List.length f.l
  simp only [List.length_append,List.length_cons] at e
  omega

theorem split (lp : (a.leaf p).side = s) (lq : (a.leaf q).side = s)
    (dif : bit f.left v ≠ bit f.right v) :
    ((a.leaf p).axis v+s/2 ≤ (f.common a).axis v ∧
      (f.common a).axis v+s/2 ≤ (a.leaf q).axis v) ∨
    ((a.leaf q).axis v+s/2 ≤ (f.common a).axis v ∧
      (f.common a).axis v+s/2 ≤ (a.leaf p).axis v) := by
  have first := within_child (f.common a) f.left f.first v (by rw [(f.paths a).1,lp])
  have second := within_child (f.common a) f.right f.second v
    (by rw [(f.paths a).2,lq])
  rw [(f.paths a).1] at first
  rw [(f.paths a).2] at second
  cases u : bit f.left v <;> cases w : bit f.right v <;> simp [u,w] at dif first second
  · exact Or.inl ⟨first,second⟩
  · exact Or.inr ⟨second,first⟩

theorem equal_bit (lp : (a.leaf p).side = s) (lq : (a.leaf q).side = s)
    (eq : (a.leaf p).axis v = (a.leaf q).axis v) :
    bit f.left v = bit f.right v := by
  have pos : 0 < s := lp ▸ (a.leaf p).pos
  by_contra ne
  rcases f.split a lp lq ne with h|h <;> linarith only [h,eq,pos]

end Fork

theorem center_injective (len : p.length = q.length)
    (ex : (a.leaf p).x = (a.leaf q).x) (ey : (a.leaf p).y = (a.leaf q).y) : p = q := by
  by_contra ne
  obtain ⟨f⟩ := fork_exists len ne
  have side : (a.leaf q).side = (a.leaf p).side := by rw [leaf_side,leaf_side,len]
  exact f.differs (Prod.ext (f.equal_bit a (v := true) rfl side ex)
    (f.equal_bit a (v := false) rfl side ey))

structure Adjacent (P Q : DyadicSquare) (s : ℝ) (v : Bool) : Prop where
  normal : P.axis v + s = Q.axis v
  along : P.axis (!v) = Q.axis (!v)

theorem Fork.midline (f : Fork p q) (lp : (a.leaf p).side = s) (lq : (a.leaf q).side = s)
    (adj : Adjacent (a.leaf p) (a.leaf q) s v) :
    (a.leaf p).axis v + s/2 = (f.common a).axis v := by
  have pos : 0 < s := lp ▸ (a.leaf p).pos
  have dif : bit f.left v ≠ bit f.right v := by
    have eq := f.equal_bit a lp lq adj.along
    intro same
    apply f.differs
    cases v
    · exact Prod.ext eq same
    · exact Prod.ext same eq
  rcases f.split a lp lq dif with h|h <;> linarith only [h,adj.normal,pos]

namespace Adjacent
open Cylinder
variable {P Q : DyadicSquare} (adj : Adjacent P Q s v)

def edge (lp : P.side = s) (lq : Q.side = s) : CommonSide P Q s := by
  cases v with
  | false => exact CommonSide.horizontal lp lq adj.along adj.normal
  | true => exact CommonSide.vertical lp lq adj.normal adj.along

theorem edge_across (lp : P.side = s) (lq : Q.side = s) :
    (adj.edge lp lq).Across v := by
  cases v with
  | false => exact CommonSide.horizontal_across lp lq adj.along adj.normal
  | true => exact CommonSide.vertical_across lp lq adj.normal adj.along

theorem unique {r : Path} (len : p.length = r.length)
    (one : Adjacent (a.leaf p) Q s v) (two : Adjacent (a.leaf r) Q s v) : p = r := by
  have u := add_right_cancel (one.normal.trans two.normal.symm)
  have z := one.along.trans two.along.symm
  cases v
  · exact center_injective (a := a) len z u
  · exact center_injective (a := a) len u z

end Adjacent

end Thomson.Competitor.DyadicSquare
