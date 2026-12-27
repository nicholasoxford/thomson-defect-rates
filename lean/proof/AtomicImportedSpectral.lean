module

public import AtomicImportedCorrection
public import SphericalCrystallization.External.Triangular.Schwartz.InputCLM
public import SphericalCrystallization.External.Triangular.Construction.SpectralProduct
public import WaveCommon

/-!
# Uniform operator bounds for the triangular spectral families

The infinite tail and the finite trigonometric part are evaluated by
fixed bounded operators on real ℓ¹ spaces. This transfers continuity
in coefficient norm to continuity in spectral operator norm.
-/
@[expose] public section
noncomputable section
namespace Thomson.Email.Imported
set_option synthInstance.maxSize 4096
open scoped lp
open OAI.AtomicTriangular.Construction OAI.AtomicTriangular.L1Kernel

section Columns

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ι → E) (M : ℝ) (bound : ∀ i, ‖T i‖ ≤ M)

include bound in
private theorem column_summable (v : ℓ¹(ι,ℝ)) : Summable (fun i => v i • T i) := by
  apply Summable.of_norm_bounded ((l1_summable v).mul_right M)
  intro i
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

include bound in
private theorem column_bound (v : ℓ¹(ι,ℝ)) :
    ‖∑' i, v i • T i‖ ≤ M * ‖v‖ := by
  rw [l1_norm]
  apply norm_series_bound _ _ (l1_summable v) M
  intro i
  rw [norm_smul, Real.norm_eq_abs, mul_comm M]
  exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

private def columnMap : ℓ¹(ι,ℝ) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun v => ∑' i, v i • T i
      map_add' := by
        intro v w
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (column_summable T M bound v).tsum_add (column_summable T M bound w)
      map_smul' := by
        intro r v
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (column_summable T M bound v).tsum_const_smul r }
    M (column_bound T M bound)

end Columns

private theorem from_columns {X ι : Type} [TopologicalSpace X] [CompactSpace X] (T : ι → C(X,ℂ) →L[ℂ] ℂ)
    (M : ℝ) (bound : ∀ i, ‖T i‖ ≤ M) (offset : C(X,ℂ) →L[ℂ] ℂ)
    {v : ℝ → ℓ¹(ι,ℝ)} (cv : Continuous v) {B : ℝ} (nn : 0 ≤ B)
    (hv : ∀ u, ‖v u‖ ≤ B) :
    BoundedSpectral (fun u => offset + ∑' i, (v u i : ℂ) • T i) := by
  let L := columnMap T M bound
  have eq (u : ℝ) : (∑' i, (v u i : ℂ) • T i) = L (v u) := by
    change _ = ∑' i, v u i • T i
    apply tsum_congr
    intro i
    apply ContinuousLinearMap.ext
    intro f
    change (v u i : ℂ) * T i f = v u i • T i f
    exact Complex.real_smul.symm
  simp_rw [eq]
  refine ⟨continuous_const.add (L.continuous.comp cv),
    ‖offset‖ + ‖L‖ * B, by positivity, ?_⟩
  intro u _
  exact (norm_add_le offset (L (v u))).trans (add_le_add le_rfl
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv u) (norm_nonneg _))))

def input (side : Fin 2) (u : ℝ) : InputCoefficients :=
  actualInput side (gaussianZ ((max 1 u)^2))
    (gaussianZ_clamp_bounds u).1 (gaussianZ_clamp_bounds u).2.le

/-- The constant spectral column is independent of the Gaussian parameter. -/
theorem tail_bounded (side : Fin 2) :
    BoundedSpectral (fun u => tailSpectral (input side u)) := by
  simp_rw [input, actualInput, tailSpectral_product]
  refine from_columns tailColumnSpectral 119 tailColumnSpectral_norm _
    (actualTail_path side) (B := 3/10^9) (by norm_num) ?_
  intro u
  exact (actualTail_norm side (gaussianZ_clamp_bounds u).1
    (gaussianZ_clamp_bounds u).2.le).le

theorem finite_bounded (side : Fin 2) :
    BoundedSpectral (fun u => finiteSpectral (input side u)) := by
  let T := fun j : Fin 22 => atomSpectral (finiteColumn ⟨j.val,by omega⟩)
  have bound (j : Fin 22) : ‖T j‖ ≤ ∑ k, ‖T k‖ :=
    Finset.single_le_sum (f := fun k => ‖T k‖) (fun i _ => norm_nonneg (T i)) (Finset.mem_univ j)
  have h := from_columns T _ bound 0 (actualTrigonometric_path side)
    (B := 300001/100000) (by norm_num) (fun u =>
      (actualTrigonometric_norm side (gaussianZ_clamp_bounds u).1
        (gaussianZ_clamp_bounds u).2.le).le)
  simpa only [input, actualInput, finiteSpectral_coefficient, T, tsum_fintype, zero_add] using h

end Thomson.Email.Imported
