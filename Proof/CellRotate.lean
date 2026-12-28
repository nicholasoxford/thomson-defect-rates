module

public import CellLaw

@[expose] public section

/-!
# Rotating a triangular spreading law

A sixty-degree rotation permutes the lattice sites. Moving the rotation
onto the strain and the translation therefore preserves the Gaussian
tiling identity. Three rotations give central reflection.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory

theorem rot_continuous : Continuous rot := by unfold rot; fun_prop

theorem rot_three (x : Vec) : rot (rot (rot x)) = -x := by
  have sq : √(3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have cube : √(3:ℝ)^3 = √3 * 3 := by rw [pow_succ, sq, mul_comm]
  ext <;> simp only [rot, Prod.fst_neg, Prod.snd_neg] <;> ring_nf <;>
    rw [sq,cube] <;> ring

theorem rot_six (x : Vec) : rot (rot (rot (rot (rot (rot x))))) = x := by
  rw [rot_three, rot_three, neg_neg]

theorem quad_rot (g : Strain) (x : Vec) : quad g (rot x) = quad g.turn x := by
  dsimp [quad,Strain.turn,rot]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem quad_zero_rot (x : Vec) : quad Strain.zero (rot x) = quad Strain.zero x := by
  rw [quad_rot, show Strain.zero.turn = Strain.zero by simp [Strain.zero,Strain.turn]]

theorem turn_det (g : Strain) : g.turn.det = g.det := by
  dsimp [Strain.det, Strain.turn]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem Tiling.rotated {μ : Measure Vec} (P : Tiling μ) : Tiling (μ.map rot) := by
  intro g hg hd t ht p
  have h1 : g.turn.norm2 ≤ 1/16 := by rwa [Strain.turn_norm2]
  have h2 : g.turn.det = 1 := by rwa [turn_det]
  let q := rot (rot (-p))
  have hq : rot q = p := by dsimp [q]; rw [rot_three,neg_neg]
  refine shift.hasSum_iff.mp ?_
  refine (P h1 h2 ht q).congr_fun fun i => ?_
  have ct : Continuous (fun y => gauss g t (node (shift i) + y - p)) := by
    unfold gauss quad
    fun_prop
  rw [Function.comp_apply, integral_map rot_continuous.measurable.aemeasurable
    ct.aestronglyMeasurable]
  simp only [gauss, ← quad_rot, rot_sub, rot_add, hq, node, rot_site]

end Thomson.Competitor.Planar

