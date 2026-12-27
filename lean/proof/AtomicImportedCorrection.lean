module

public import AtomicImportedTarget
public import SphericalCrystallization.External.Triangular.Construction.ActualInput

/-!
# Continuity of the corrected interpolation coefficients

Only the finite vectors and the target in ℓ¹ depend on the parameter.
The inverse in the Schur complement is one fixed continuous linear map
for each sign, so no interchange with the defining Neumann series is needed.
-/
@[expose] public section
noncomputable section
namespace OAI.AtomicTriangular.Construction
open scoped BigOperators Topology lp
open OAI.AtomicTriangular.L1Kernel

private theorem finite_path {I : Type} [Fintype I] (f : ℝ → ℓ¹(I,ℝ))
    (hf : ∀ i, Continuous (fun u => f u i)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have c : Continuous (fun u => dist (f u) (f a)) := by
    simp only [dist_eq_norm, l1_norm, tsum_fintype, lp.coeFn_sub, Pi.sub_apply]
    exact continuous_finsetSum _ fun i _ => ((hf i).sub continuous_const).abs
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [dist_self] using (c.continuousAt (x := a)).tendsto

private theorem parameter_path (j : Fin 8) :
    Continuous (fun u : ℝ => actualParameter (gaussianZ ((max 1 u)^2)) j) := by
  have cz := gaussianZ_clamp_continuous
  have ce (d : ℝ) : Continuous (fun u : ℝ => Real.exp (d / gaussianZ ((max 1 u)^2))) :=
    Real.continuous_exp.comp (continuous_const.div cz
      (fun u => (gaussianZ_clamp_bounds u).1.ne'))
  fin_cases j
  · exact cz
  · exact continuous_const (y := (1 : ℝ))
  · exact cz.mul (ce (-2))
  · exact ce (-2)
  · exact cz.mul (ce (-3))
  · exact ce (-3)
  · exact cz.mul (ce (-6))
  · exact ce (-6)

private theorem finiteResidual_path :
    Continuous (fun u : ℝ => finiteResidual (gaussianZ ((max 1 u)^2))) := by
  apply finite_path
  intro i
  change Continuous (fun u : ℝ => if i.val < 8 then 0 else
    gaussianTarget H (gaussianZ ((max 1 u)^2)) (finiteNode ⟨i.val/2,by omega⟩)
      ⟨i.val%2,by omega⟩)
  by_cases hi : i.val < 8
  · simp only [ite_eq_left hi]
    exact continuous_const
  · simp only [ite_eq_right hi]
    exact gaussianTarget_continuous_of_pos gaussianZ_clamp_continuous
      (fun u => (gaussianZ_clamp_bounds u).1) H _ _

private theorem finiteApprox_path (side : Fin 2) :
    Continuous (fun u : ℝ => finiteApprox side (actualParameter (gaussianZ ((max 1 u)^2)))) := by
  apply finite_path
  intro i
  change Continuous (fun u : ℝ => ∑ j : Fin 8,
    Acoefficient side i.castSucc j * actualParameter (gaussianZ ((max 1 u)^2)) j)
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (parameter_path j)

private theorem approximationTailResidual_path (e : Fin 2) :
    Continuous (fun u : ℝ => approximationTailResidual e (gaussianZ ((max 1 u)^2))
      (gaussianZ_clamp_bounds u).1 (gaussianZ_clamp_bounds u).2.le) := by
  have c₀ := finiteApprox_path 0
  have c₁ := finiteApprox_path 1
  by_cases he : e.val = 0
  · simp only [approximationTailResidual, ite_eq_left he]
    exact tailTarget_continuous.add ((CallOperator.continuous.comp (c₀.add c₁)).sub
      (AallOperator.continuous.comp (c₀.add c₁)))
  · simp only [approximationTailResidual, ite_eq_right he]
    exact tailTarget_continuous.add (((CallOperator.continuous.comp (c₁.sub c₀)).sub
      (AallOperator.continuous.comp (c₀.sub c₁))).add continuous_const)

private theorem actualTailSplit_path (e : Fin 2) :
    Continuous (fun u : ℝ => actualTailSplit e (gaussianZ ((max 1 u)^2))
      (gaussianZ_clamp_bounds u).1 (gaussianZ_clamp_bounds u).2.le) :=
  (Schur.neumann (Schur.tailOperator (splitL e) (splitB e) (splitK e) (splitD e))).continuous.comp
    ((approximationTailResidual_path e).add
      ((splitK e).continuous.comp ((splitL e).continuous.comp finiteResidual_path)))

private theorem actualFiniteSplit_path (e : Fin 2) :
    Continuous (fun u : ℝ => actualFiniteSplit e (gaussianZ ((max 1 u)^2))
      (gaussianZ_clamp_bounds u).1 (gaussianZ_clamp_bounds u).2.le) :=
  (splitL e).continuous.comp (finiteResidual_path.add
    ((splitB e).continuous.comp (actualTailSplit_path e)))

theorem actualTail_path (side : Fin 2) :
    Continuous (fun u : ℝ => actualTail side (gaussianZ ((max 1 u)^2))
      (gaussianZ_clamp_bounds u).1 (gaussianZ_clamp_bounds u).2.le) := by
  by_cases hs : side.val = 0
  · simp only [actualTail, ite_eq_left hs]
    exact ((actualTailSplit_path 0).add (actualTailSplit_path 1)).const_smul (1/2 : ℝ)
  · simp only [actualTail, ite_eq_right hs]
    exact ((actualTailSplit_path 0).add (actualTailSplit_path 1).neg).const_smul (1/2 : ℝ)

private theorem actualFiniteError_path (side : Fin 2) :
    Continuous (fun u : ℝ => actualFiniteError side (gaussianZ ((max 1 u)^2))
      (gaussianZ_clamp_bounds u).1 (gaussianZ_clamp_bounds u).2.le) := by
  by_cases hs : side.val = 0
  · simp only [actualFiniteError, ite_eq_left hs]
    exact ((actualFiniteSplit_path 0).add (actualFiniteSplit_path 1)).const_smul (1/2 : ℝ)
  · simp only [actualFiniteError, ite_eq_right hs]
    exact ((actualFiniteSplit_path 0).add (actualFiniteSplit_path 1).neg).const_smul (1/2 : ℝ)

private theorem extend_path {f : ℝ → FiniteCoefficients} (hf : Continuous f) :
    Continuous (fun u => extendFiniteError (f u)) := by
  apply finite_path
  intro i
  change Continuous (fun u => if hi : i.val < 2 then 0 else f u ⟨i.val-2,by omega⟩)
  by_cases hi : i.val < 2
  · simp only [dite_eq_left hi]
    exact continuous_const
  · simp only [dite_eq_right hi]
    exact (lp.evalCLM ℝ (fun _ : Fin 20 => ℝ) 1 ⟨i.val-2,by omega⟩).continuous.comp hf

theorem actualTrigonometric_path (side : Fin 2) :
    Continuous (fun u : ℝ => actualTrigonometric side (gaussianZ ((max 1 u)^2))
      (gaussianZ_clamp_bounds u).1 (gaussianZ_clamp_bounds u).2.le) :=
  (finiteApprox_path side).add (extend_path (actualFiniteError_path side))

end OAI.AtomicTriangular.Construction
