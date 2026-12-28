module

public import AtlasFamily
public import AtlasTaylorDeriv

@[expose] public section

/-! # Quantitative estimates for a period choice on a whole side

The remaining inputs here are the two adjacent squares and a choice
of actual horizontal/vertical segments on their edge.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Segment
open Planar
variable {h s : ℝ}

theorem period_control {N : ℕ}
    (hh : 0 < h) (small : 2000*(1+Chord.size)^2*h ≤ 1)
    (a : DyadicSquare) (p q : DyadicSquare.Path)
    (lp : (a.leaf p).side = s) (lq : (a.leaf q).side = s)
    (hs : s ≤ 1/2000000) (mesh : h ≤ s^4)
    (chain : ℕ → Segment h)
    (link : ∀ i < N, (chain i).compatible (a.leaf p) (a.leaf q))
    (left : ∀ i < N, (chain i).left ∈ (a.leaf p).box ∩ (a.leaf q).box)
    (right : ∀ i < N, (chain i).right ∈ (a.leaf p).box ∩ (a.leaf q).box)
    (lengths : ∀ i < N, (chain i).w ≤ 2*h/a.side^2) :
    ∃ (pick : ℕ → Index) (k : ℕ → ℝ),
      (∀ j < N, ∃ b : Bool, Rounded h ((chain j).chord.aim h b) (pick j)) ∧
      (∀ j < N, (chain j).chord.StripBound (h • node (pick j)) (k j)
        h (2*h/a.side^2) (2*10^12)) ∧
      (∀ j, j+1 < N →
        (chain j).primitive (h • node (pick j)) (chain j).right + k j =
          (chain (j+1)).primitive (h • node (pick (j+1))) (chain (j+1)).left + k (j+1)) := by
  have pos := a.pos
  have ps : 0 < s := lp ▸ (a.leaf p).pos
  have hp : h ≤ a.side^4 :=
    mesh.trans (pow_le_pow_left₀ ps.le (by rw [← lp]; exact a.side_le p) 4)
  have sq : (2*h/a.side^2)^2 ≤ 4*h := by
    rw [div_pow,← pow_mul,show (2:ℕ)*2=4 by decide,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp hh.le]
  have short : 2*h/a.side^2 ≤ 1 := by
    have ht : 4*h ≤ 1 := by
      linarith only [mesh,pow_le_pow_left₀ ps.le hs 4]
    exact (sq_le_sq₀ (by positivity) zero_le_one).mp (by linarith only [sq,ht])
  apply balanced_strip hh (by positivity) short sq small chain lengths
  intro i hi
  refine ⟨10^12*a.side^2,?_,?_⟩
  · simpa only [Chord.Hessian,Chord.a,Chord.b,chord,shift,sub_sub_cancel] using
      (chain i).dyadic a p q (link i hi) lp lq hs mesh (left i hi) (right i hi)
  · apply le_of_eq
    field_simp

end Thomson.Competitor.Cylinder.Segment

