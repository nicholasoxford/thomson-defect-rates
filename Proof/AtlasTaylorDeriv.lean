module

public import AtlasTaylorBounds
public import AtlasRootDeriv

@[expose] public section

/-!
# Differentiation and simultaneous control along the edge

The mixed polynomial, its gradient and its Hessian are differentiated
along arbitrary paths. A single family of lattice choices and additive
constants works at all displacements in every enlarged interval.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

variable {x y : ℝ → ℝ} {x' y' t : ℝ}

theorem Jet.potential_deriv (j : Jet) (x₀ : ℝ)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => j.potential x₀ (x s) (y s))
      (j.ordinate (x t) (y t)*x' + j.longitude x₀ (x t) (y t)*y') t := by
  have q := ((((hx.fun_pow 2).const_mul j.b).add
    ((hx.const_mul (2*j.a)).mul hy)).add ((hy.fun_pow 2).const_mul j.c)).div_const 2
  have c := (((((hx.fun_pow 3).const_mul j.l).add
    (((hx.fun_pow 2).const_mul (3*j.m)).mul hy)).add
    ((hx.const_mul (3*j.n)).mul (hy.fun_pow 2))).add
    ((hy.fun_pow 3).const_mul j.o)).div_const 6
  refine (((hy.const_mul x₀).add q).add c).congr_deriv ?_
  unfold Jet.ordinate Jet.longitude
  norm_num
  ring

namespace Chord

variable (e : Chord) (σ : Vec)

theorem glue_deriv (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => e.glue σ (x s) (y s))
      (e.dU σ (x t) (y t)*x' + e.dY σ (x t) (y t)*y') t := by
  have d := hx.const_add e.u
  have first := e.first.potential_deriv e.x₁ (d.sub_const σ.1) (hy.const_add e.y₁)
  have second := e.second.potential_deriv e.x₂ d (hy.const_add e.y₂)
  refine ((first.add (d.const_mul σ.2)).sub second).congr_deriv ?_
  unfold dU dY
  ring

theorem dU_deriv (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => e.dU σ (x s) (y s))
      (e.dB σ (x t) (y t)*x' + e.dA σ (x t) (y t)*y') t := by
  have d := hx.const_add e.u
  have first := e.first.ordinate_deriv (d.sub_const σ.1) (hy.const_add e.y₁)
  have second := e.second.ordinate_deriv d (hy.const_add e.y₂)
  refine ((first.add_const σ.2).sub second).congr_deriv ?_
  unfold dB dA
  ring

theorem dY_deriv (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => e.dY σ (x s) (y s))
      (e.dA σ (x t) (y t)*x' + e.dC σ (x t) (y t)*y') t := by
  have d := hx.const_add e.u
  have first := e.first.longitude_deriv e.x₁ (d.sub_const σ.1) (hy.const_add e.y₁)
  have second := e.second.longitude_deriv e.x₂ d (hy.const_add e.y₂)
  refine (first.sub second).congr_deriv ?_
  unfold dA dC
  ring

theorem dA_deriv (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => e.dA σ (x s) (y s))
      ((e.first.m - e.second.m)*x' + (e.first.n - e.second.n)*y') t := by
  simp_rw [dA_step]
  exact ((hx.const_mul _).const_add _).add (hy.const_mul _)

theorem dB_deriv (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => e.dB σ (x s) (y s))
      ((e.first.l - e.second.l)*x' + (e.first.m - e.second.m)*y') t := by
  simp_rw [dB_step]
  exact ((hx.const_mul _).const_add _).add (hy.const_mul _)

theorem dC_deriv (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => e.dC σ (x s) (y s))
      ((e.first.n - e.second.n)*x' + (e.first.o - e.second.o)*y') t := by
  simp_rw [dC_step]
  exact ((hx.const_mul _).const_add _).add (hy.const_mul _)

end Chord

namespace Segment
variable {h W D : ℝ}

theorem balanced_strip {N : ℕ} (hh : 0 < h) (hw : 0 < W) (hs : W ≤ 1)
    (sq : W^2 ≤ 4*h) (small : 2000*(1+Chord.size)^2*h ≤ 1)
    (chain : ℕ → Segment h) (lengths : ∀ j < N, (chain j).w ≤ W)
    (matchH : ∀ j < N, ∃ E, (chain j).chord.Hessian E ∧ E*W ≤ D*h) :
    ∃ (pick : ℕ → Index) (k : ℕ → ℝ),
      (∀ j < N, ∃ b : Bool, Rounded h ((chain j).chord.aim h b) (pick j)) ∧
      (∀ j < N, (chain j).chord.StripBound (h • node (pick j)) (k j) h W D) ∧
      (∀ j, j+1 < N →
        (chain j).primitive (h • node (pick j)) (chain j).right + k j =
          (chain (j+1)).primitive (h • node (pick (j+1))) (chain (j+1)).left + k (j+1)) := by
  obtain ⟨pick,k,rnd,amount,endpoints⟩ := balanced hh hw small chain lengths
  refine ⟨pick,k,rnd,?_,endpoints⟩
  intro j hj
  obtain ⟨E,he,cost⟩ := matchH j hj
  exact (chain j).stripBound hh (lengths j hj) hs sq small he cost
    (rnd j hj) (amount j hj).1

end Segment
end Thomson.Competitor.Cylinder
