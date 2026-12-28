module

public import AtlasSegment

@[expose] public section

/-! # Actual endpoint values along a physical edge

The period selection uses only the two endpoints of each interval.
The resulting translated potentials differ by an additive constant on
the chosen reference value at each common endpoint.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Segment
open Planar

variable {h W : ℝ} (e : Segment h)

/-- The gradient of the first potential encodes the translated planar
chart. Both potentials are evaluated on the unchanged second grid. -/
def primitive (τ p : Vec) :=
  let a := e.k.solveU e.x₂ p.1 (p.2-e.k.z)
  e.j.shifted e.x₁ a (p.2-e.j.z) τ - e.k.potential e.x₂ a (p.2-e.k.z)

theorem diff_eq (τ : Vec) :
    e.chord.diff τ = e.primitive τ e.right - e.primitive τ e.left := by
  obtain ⟨a,b,c,d⟩ := e.ends
  have vr : e.y₁+e.w*e.s/2 = e.right.2-e.j.z := by
    unfold y₁
    unfold v at c
    linarith only [c]
  have vl : e.y₁-e.w*e.s/2 = e.left.2-e.j.z := by
    unfold y₁
    unfold v at d
    linarith only [d]
  simp only [Chord.diff,chord,Jet.increment,a,b,c,d,vr,vl,primitive,hi,lo,
    Jet.shifted,Prod.fst_zero,Prod.snd_zero,sub_zero,zero_mul,add_zero]
  ring

def endpoint (τ : Vec) (right : Bool) := e.primitive τ (if right then e.right else e.left)

theorem balanced {N : ℕ} (hh : 0 < h) (hw : 0 < W)
    (small : 2000*(1+Chord.size)^2*h ≤ 1) (chain : ℕ → Segment h)
    (lengths : ∀ j < N, (chain j).w ≤ W) :
    ∃ (pick : ℕ → Index) (k : ℕ → ℝ),
      (∀ j < N, ∃ b : Bool, Rounded h ((chain j).chord.aim h b) (pick j)) ∧
      (∀ j < N,
        |(chain j).primitive (h • node (pick j)) (chain j).left + k j| ≤ Chord.bound W h ∧
        |(chain j).primitive (h • node (pick j)) (chain j).right + k j| ≤ Chord.bound W h) ∧
      (∀ j, j+1 < N →
        (chain j).primitive (h • node (pick j)) (chain j).right + k j =
          (chain (j+1)).primitive (h • node (pick (j+1))) (chain (j+1)).left + k (j+1)) := by
  obtain ⟨pick,choice,amount⟩ := Chord.edge hh hw small (fun j => (chain j).chord)
    (N := N) (fun j hj => ⟨(chain j).conditions,lengths j hj⟩)
  let l (j : ℕ) := (chain j).primitive (h • node (pick j)) (chain j).left
  let r (j : ℕ) := (chain j).primitive (h • node (pick j)) (chain j).right
  let S (j : ℕ) := ∑ t ∈ Finset.range j, (chain t).chord.diff (h • node (pick t))
  let k (j : ℕ) := S j - l j
  have left (j : ℕ) : l j + k j = S j := add_sub_cancel _ _
  have right (j : ℕ) : r j + k j = S (j+1) := by
    have q : S (j+1) = S j + (r j - l j) := by
      unfold S
      rw [Finset.sum_range_succ,diff_eq]
    rw [q]
    unfold k
    ring
  refine ⟨pick,k,choice,?_,?_⟩
  · intro j hj
    change |l j+k j| ≤ _ ∧ |r j+k j| ≤ _
    rw [left,right]
    exact ⟨amount j hj.le,amount (j+1) hj⟩
  · intro j _
    exact (right j).trans (left _).symm

end Thomson.Competitor.Cylinder.Segment

