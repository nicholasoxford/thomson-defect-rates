module

public import AtlasLeafFork
public import AtlasLeafScale

@[expose] public section

/-!
# All leaf charts on a complete dyadic level

Only root, level and scale hypotheses are inputs. The predecessor
on each axis, if present, is unique. The first separating square
determines the width independently for each adjacent pair. There is
no need to supply any choices of polynomials, lattice translations,
support disjointness, or slots for neighboring leaves.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Blend Planar DyadicSquare CommonSide

private def pieces_of_eq {A P Q : DyadicSquare} {s w h : ℝ}
    (u v : Path) (eu : A.leaf u = P) (ev : A.leaf v = Q)
    (c : CommonSide P Q s) (d : Subdivision s w)
    (hp : P.Regular) (hq : Q.Regular) (lp : P.side = s) (lq : Q.side = s)
    (tiny : s ≤ 1/2000000) (hh : 0 < h) (mesh : h ≤ s^4)
    (small : 2000*(1+Chord.size)^2*h ≤ 1)
    (scale : w = h/A.side^2) : c.Pieces d hp hq h := by
  subst P Q
  exact dyadicPieces A u v c d hp hq lp lq tiny hh mesh small scale

structure DyadicLevel where
  root : DyadicSquare
  regular : root.Regular
  level : ℕ
  s : ℝ
  size : root.side / 2^level = s
  tiny : s ≤ 1/2000000
  h : ℝ
  pos : 0 < h
  mesh : h ≤ s^4
  small : 2000*(1+Chord.size)^2*h ≤ 1
  step : edgeFactor*root.side^2 ≤ 1/16

namespace DyadicLevel
variable (A : DyadicLevel)

abbrev Node := {p : Path // p.length = A.level}
def tile (i : A.Node) := A.root.leaf i.val
def L := 2*√A.h
def γ := edgeFactor*A.h

theorem reg (i : A.Node) : (A.tile i).Regular := A.regular.descend _
theorem tile_size (i : A.Node) : (A.tile i).side = A.s := by
  rw [tile,leaf_side,i.property,A.size]

theorem budget : 16*edgeCost*A.h ≤ A.γ :=
  mul_le_mul_of_nonneg_right (by unfold edgeFactor; linarith) A.pos.le

theorem regularizer : 0 < A.γ := mul_pos edgeFactor_pos A.pos

theorem taper : 0 < A.L := mul_pos (by norm_num) (sqrt_pos_of_pos A.pos)

theorem ends : 6*A.L < A.s := by
  have pos : 0 < A.s := A.size ▸ div_pos A.root.pos (by positivity)
  have root : √A.h ≤ A.s^2 := (sqrt_le_iff).mpr ⟨sq_nonneg _,by rw [←pow_mul]; exact A.mesh⟩
  unfold L
  linarith only [root,mul_le_mul_of_nonneg_left A.tiny pos.le,pos]

variable {A} {i j : A.Node} {v : Bool}

def Adj (A : DyadicLevel) (i j : A.Node) (v : Bool) : Prop :=
  Adjacent (A.tile i) (A.tile j) A.s v

theorem predecessor_unique {i' : A.Node} (e : A.Adj i j v) (e' : A.Adj i' j v) : i = i' :=
  Subtype.ext (Adjacent.unique (a := A.root) (i.property.trans i'.property.symm) e e')

def fork (e : A.Adj i j v) : Fork i.val j.val :=
  Classical.choice (fork_exists (i.property.trans j.property.symm) (by
    intro eq
    have ne := (show Adjacent (A.tile i) (A.tile j) A.s v from e).normal
    have pos := (A.tile j).pos
    rw [A.tile_size] at pos
    rw [show A.tile i = A.tile j from congrArg A.root.leaf eq] at ne
    linarith only [pos,ne]))

def ancestor (e : A.Adj i j v) := (fork e).common A.root

theorem midline (e : A.Adj i j v) :
    (A.tile i).axis v + A.s/2 = (ancestor e).axis v :=
  (fork e).midline (a := A.root) (A.tile_size i) (A.tile_size j) e

theorem depth_lt (e : A.Adj i j v) : (fork e).stem.length < A.level :=
  (fork e).depth.trans_eq i.property

theorem ancestor_size (e : A.Adj i j v) :
    (ancestor e).side = A.root.side / 2^(fork e).stem.length :=
  A.root.leaf_side _

theorem width (e : A.Adj i j v) :
    0 < A.h/(ancestor e).side^2 ∧ A.h/(ancestor e).side^2 ≤ A.s ∧
      A.h/(ancestor e).side^2 ≤ A.L := by
  have eq : (ancestor e).leaf ((fork e).left :: (fork e).first) = A.tile i :=
    ((fork e).paths A.root).1
  exact dyadic_width (ancestor e) _ ((congrArg DyadicSquare.side eq).trans (A.tile_size i)) A.tiny A.pos A.mesh

theorem reg_width (e : A.Adj i j v) : A.γ ≤ (A.h/(ancestor e).side^2)/16 := by
  apply dyadic_tip (ancestor e) A.pos
  have step : (ancestor e).side ≤ A.root.side := A.root.side_le _
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ancestor e).pos.le step 2) edgeFactor_pos.le).trans A.step

def incoming (e : A.Adj i j v) :
    Inlet (A.tile j) (A.reg j) A.s A.L A.h A.γ v := by
  let f := fork e
  have adj : Adjacent (A.tile i) (A.tile j) A.s v := e
  have hw := width e
  let d := Subdivision.byFloor hw.1 hw.2.1
  refine ⟨A.tile i,A.reg i,A.tile_size i,adj.edge (A.tile_size i) (A.tile_size j),
    adj.edge_across _ _,A.h/(ancestor e).side^2,d,?_,hw.2.2,
    by linarith only [reg_width e,hw.1]⟩
  exact pieces_of_eq (A := ancestor e) _ _ (f.paths A.root).1 (f.paths A.root).2
    _ d (A.reg i) (A.reg j) (A.tile_size i) (A.tile_size j) A.tiny A.pos A.mesh A.small rfl

variable (A)

def slot (j : A.Node) (v : Bool) :
    Option (Inlet (A.tile j) (A.reg j) A.s A.L A.h A.γ v) := by
  classical
  exact if h : ∃ i : A.Node, A.Adj i j v then some (incoming h.choose_spec) else none

def chart (j : A.Node) : LeafChart (A.tile j) (A.reg j) A.s A.L A.h A.γ :=
  ⟨A.tile_size j,A.tiny,A.pos,A.taper,A.regularizer,A.budget,A.slot j⟩

variable {A}

theorem present (e : A.Adj i j v) : (A.chart j).side v = some (incoming e) := by
  classical
  change A.slot j v = _
  have hex : ∃ i : A.Node, A.Adj i j v := ⟨i,e⟩
  rw [slot,dite_eq_left hex]
  have eq := predecessor_unique hex.choose_spec e
  have chosen : ∀ i' : A.Node, ∀ e' : A.Adj i' j v, i' = i → incoming e' = incoming e := by
    rintro i' e' rfl
    rfl
  exact congrArg some (chosen _ hex.choose_spec eq)

theorem absent (e : ¬ ∃ i : A.Node, A.Adj i j v) : (A.chart j).side v = none := by
  classical
  change A.slot j v = _
  rw [slot,dite_eq_right e]

end DyadicLevel
end Thomson.Competitor.Cylinder
