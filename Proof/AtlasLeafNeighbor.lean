module

public import AtlasLeafGrid

@[expose] public section

/-!
# Which grid boxes can meet the retained disk?

If the centers differ on the first axis, project the test point onto
the strip of the center leaf along the second axis. The resulting
neighbor is an actual leaf of the same grid. The terminal cuts on
their shared side force the second coordinates of the two original
leaves to coincide. This also covers disks centered on a seam.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.DyadicLevel
open DyadicSquare Real

variable {A : DyadicLevel} {i j : A.Node} {v : Bool} {p z : Grid} {ℓ r : ℝ}

theorem walls (inside : p ∈ (A.tile i).box) (v : Bool) :
    0 ≤ wall (A.tile i) A.s v p ∧ wall (A.tile i) A.s v p ≤ A.s := by
  cases v <;> simp only [wall,ite_true,Bool.false_eq_true,ite_false] <;>
    constructor <;> linarith only [abs_le.mp inside.1,abs_le.mp inside.2,A.tile_size i]

theorem wall_dist_iff (Q : DyadicSquare) (s : ℝ) (v : Bool) :
    dist p z ≤ r ↔
      |wall Q s v p-wall Q s v z| ≤ r ∧ |wall Q s (!v) p-wall Q s (!v) z| ≤ r := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  cases v <;> simp only [wall,ite_true,Bool.false_eq_true,ite_false,Bool.not_true,
    Bool.not_false,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  · exact and_comm

namespace Adj

theorem normal (e : A.Adj i j v) (x : Grid) :
    wall (A.tile i) A.s v x = wall (A.tile j) A.s v x + A.s := by
  have h := (show Adjacent (A.tile i) (A.tile j) A.s v from e).normal
  cases v <;> simp only [axis,wall,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;>
    linarith only [h]

theorem tangent (e : A.Adj i j v) (x : Grid) :
    wall (A.tile i) A.s (!v) x = wall (A.tile j) A.s (!v) x := by
  have h := (show Adjacent (A.tile i) (A.tile j) A.s v from e).along
  cases v <;> simp only [axis,wall,ite_true,Bool.false_eq_true,ite_false,Bool.not_true,
    Bool.not_false] at h ⊢ <;> rw [h]

theorem crossing (e : A.Adj i j v)
    (both : (p ∈ (A.tile i).box ∧ z ∈ (A.tile j).box) ∨
            (p ∈ (A.tile j).box ∧ z ∈ (A.tile i).box))
    (close : dist z p ≤ r) :
    let t := wall (A.tile j) A.s (!v) p
    0 ≤ t ∧ t ≤ A.s ∧ dist p ((incoming e).c.point t) ≤ r := by
  let t := wall (A.tile j) A.s (!v) p
  have valid : 0 ≤ t ∧ t ≤ A.s := by
    rcases both with h|h
    · unfold t
      rw [←e.tangent]
      exact walls h.1 _
    · exact walls h.1 _
  refine ⟨valid.1,valid.2,?_⟩
  rw [wall_dist_iff (A.tile j) A.s v,((incoming e).across.arrival t).1,
    ((incoming e).across.arrival t).2]
  have near := (wall_dist (A.tile j) A.s v z p).trans close
  refine ⟨?_,by rw [sub_self,abs_zero]; exact dist_nonneg.trans close⟩
  rw [sub_zero,abs_le]
  rcases both with ⟨a,b⟩|⟨a,b⟩
  · constructor <;> linarith only [abs_le.mp near,(walls a v).2,(walls b v).1,
      e.normal p,dist_nonneg.trans close]
  · constructor <;> linarith only [abs_le.mp near,(walls a v).1,(walls b v).2,
      e.normal z,dist_nonneg.trans close]

end Adj

theorem Clear.interior (clear : A.Clear p ℓ) (deep : 10*A.γ ≤ ℓ)
    (touch : p ∈ (A.tile i).box) (other : z ∈ (A.tile j).box)
    (close : dist z p ≤ ℓ/128)
    (adj : A.Adj i j v ∨ A.Adj j i v) :
    let t := wall (A.tile i) A.s (!v) p
    3*A.L < t ∧ t < A.s-3*A.L := by
  let t := wall (A.tile i) A.s (!v) p
  have pos : 0 < ℓ := by linarith only [deep,A.regularizer]
  have avoid : ¬(t ≤ 3*A.L ∨ A.s-3*A.L ≤ t) := by
    intro bad
    rcases adj with e|e
    · have hit := e.crossing (Or.inl ⟨touch,other⟩) close
      have eq : t = wall (A.tile j) A.s (!v) p := e.tangent _
      rw [eq] at bad
      have bound := clear.ends e _ hit.1 hit.2.1 bad
      linarith only [bound,hit.2.2,pos]
    · have hit := e.crossing (Or.inr ⟨touch,other⟩) close
      have bound := clear.ends e _ hit.1 hit.2.1 bad
      linarith only [bound,hit.2.2,pos]
  exact ⟨lt_of_not_ge (fun h => avoid (Or.inl h)),lt_of_not_ge (fun h => avoid (Or.inr h))⟩

theorem Clear.neighbor (clear : A.Clear p ℓ) (deep : 10*A.γ ≤ ℓ)
    (cap : ℓ ≤ √A.h) (touch : p ∈ (A.tile i).box) (other : z ∈ (A.tile j).box)
    (close : dist z p ≤ ℓ/128) :
    i = j ∨ ∃ v : Bool, A.Adj i j v ∨ A.Adj j i v := by
  have short : ℓ/128 < A.L := by unfold L; linarith only [cap,sqrt_pos_of_pos A.pos]
  have small : ℓ/128 < A.s := by linarith only [short,A.ends,A.taper]
  have xy := close
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at xy
  have x := A.one_step i j true (by
    change |(A.tile j).x-(A.tile i).x| < _
    rw [abs_lt]
    constructor <;> linarith only [abs_le.mp xy.1,abs_le.mp touch.1,abs_le.mp other.1,
      A.tile_size i,A.tile_size j,small])
  have y := A.one_step i j false (by
    change |(A.tile j).y-(A.tile i).y| < _
    rw [abs_lt]
    constructor <;> linarith only [abs_le.mp xy.2,abs_le.mp touch.2,abs_le.mp other.2,
      A.tile_size i,A.tile_size j,small])
  simp only [axis,ite_true,Bool.false_eq_true,ite_false] at x y
  rcases x with eq|move
  · rcases y with same|north|south
    · exact Or.inl (Subtype.ext (center_injective (a := A.root)
        (i.property.trans j.property.symm) eq same))
    · exact Or.inr ⟨false,Or.inl ⟨north,eq⟩⟩
    · exact Or.inr ⟨false,Or.inr ⟨south,eq.symm⟩⟩
  obtain ⟨k,kx,ky⟩ := A.cross j i
  have edge : A.Adj i k true ∨ A.Adj k i true := by
    rcases move with a|a
    · exact Or.inl ⟨a.trans kx.symm,ky.symm⟩
    · exact Or.inr ⟨(congrArg (fun t => t+A.s) kx).trans a,ky⟩
  have mixed : (z.1,p.2) ∈ (A.tile k).box := by
    change |z.1-(A.tile k).x| ≤ _ ∧ |p.2-(A.tile k).y| ≤ _
    rw [kx,ky,A.tile_size]
    exact ⟨other.1.trans_eq (congrArg (fun x : ℝ => x/2) (A.tile_size j)),
      touch.2.trans_eq (congrArg (fun x : ℝ => x/2) (A.tile_size i))⟩
  have near : dist (z.1,p.2) p ≤ ℓ/128 := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le xy.1 (by simp; exact dist_nonneg.trans close)
  have inside := clear.interior deep touch mixed near edge
  change 3*A.L < p.2-(A.tile i).y+A.s/2 ∧
    p.2-(A.tile i).y+A.s/2 < A.s-3*A.L at inside
  have same : (A.tile i).y = (A.tile j).y := by
    rcases y with same|north|south
    · exact same
    · linarith only [inside,north,abs_le.mp xy.2,abs_le.mp other.2,A.tile_size j,short,A.taper]
    · linarith only [inside,south,abs_le.mp xy.2,abs_le.mp other.2,A.tile_size j,short,A.taper]
  rcases move with east|west
  · exact Or.inr ⟨true,Or.inl ⟨east,same⟩⟩
  · exact Or.inr ⟨true,Or.inr ⟨west,same.symm⟩⟩

end Thomson.Competitor.Cylinder.DyadicLevel
