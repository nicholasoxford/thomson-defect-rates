module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-! # From scalar path derivatives to operator norm bounds -/
noncomputable section
namespace Thomson.Competitor.Cylinder
open ContinuousLinearMap
open scoped ContDiff
abbrev Grid := ℝ × ℝ

def Partials (f a b : Grid → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ (x y : ℝ → ℝ) (s t u : ℝ), HasDerivAt x s u → HasDerivAt y t u →
    HasDerivAt (fun z => f (x z,y z)) (a (x u,y u)*s + b (x u,y u)*t) u

namespace Partials
variable {f a b : Grid → ℝ}

abbrev row (L : Grid →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight L

theorem row_unit {L : Grid →L[ℝ] ℝ} (h : ‖L‖ ≤ 1) : ‖row L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v • L‖ ≤ _
  rw [norm_smul,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h

theorem derivative (h : Partials f a b) :
    fderiv ℝ f = (row (fst ℝ ℝ ℝ) ∘ a) + (row (snd ℝ ℝ ℝ) ∘ b) := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  let X (s : ℝ) := p.1+s*v.1
  let Y (s : ℝ) := p.2+s*v.2
  have hx : HasDerivAt X v.1 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add p.1)
  have hy : HasDerivAt Y v.2 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add p.2)
  have e : (X 0,Y 0) = p := by simp [X,Y]
  have spec := ((h.1 p).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hx.prodMk hy) e.symm).unique (h.2 X Y _ _ _ hx hy)
  rw [e] at spec
  exact spec

theorem norm_bound (h : Partials f a b) {k : ℕ}
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) (x : Grid) :
    ‖iteratedFDeriv ℝ (k+1) f x‖ ≤
      ‖iteratedFDeriv ℝ k a x‖ + ‖iteratedFDeriv ℝ k b x‖ := by
  rw [←norm_iteratedFDeriv_fderiv,h.derivative, iteratedFDeriv_add_apply
    (((row (fst ℝ ℝ ℝ)).contDiff.comp ha).contDiffAt)
    (((row (snd ℝ ℝ ℝ)).contDiff.comp hb).contDiffAt)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((row (fst ℝ ℝ ℝ)).norm_iteratedFDeriv_comp_left ha.contDiffAt le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) (row_unit (norm_fst_le ..)))
  · exact ((row (snd ℝ ℝ ℝ)).norm_iteratedFDeriv_comp_left hb.contDiffAt le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) (row_unit (norm_snd_le ..)))

end Partials
end Thomson.Competitor.Cylinder

