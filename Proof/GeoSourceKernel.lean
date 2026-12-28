module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# Differentiating the kernel against a fixed source measure

A round measure pushed forward into three-space is singular there.
Mathlib's parameterized right convolution formula works for this
measure without any translation invariance. Restrict it to a constant
parameter and recover the ordinary right derivative formula.
-/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Set ContinuousLinearMap
open scoped Convolution ContDiff

variable {G E A F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure G} {Y : G → E} {K : G → A}

theorem derivative (L : E →L[ℝ] A →L[ℝ] F) (hy : LocallyIntegrable Y μ)
    (hk : HasCompactSupport K) (sk : ContDiff ℝ 1 K) (p : G) :
    HasFDerivAt (Y ⋆[L,μ] K) ((Y ⋆[L.precompR G,μ] fderiv ℝ K) p) p := by
  obtain ⟨B,cB,out⟩ := exists_compact_iff_hasCompactSupport.mpr hk
  let g : ℝ → G → A := fun _ => K
  let T := ContinuousLinearMap.snd ℝ ℝ G
  let I := ContinuousLinearMap.inr ℝ ℝ G
  have D := hasFDerivAt_convolution_right_with_param (g := g) L isOpen_univ cB
    (fun _ x _ hx => out x hx) hy (sk.comp contDiff_snd).contDiffOn (0,p) (mem_univ _)
  have M := D.comp p I.hasFDerivAt
  have eq (x : G) : fderiv ℝ ↿g (0,x) = (fderiv ℝ K x).comp T :=
    ((sk.differentiable one_ne_zero x).hasFDerivAt.comp (0,x) T.hasFDerivAt).fderiv
  let R : G → (ℝ × G →L[ℝ] A) := fun x => (fderiv ℝ K x).comp T
  have cp : HasCompactSupport R := HasCompactSupport.comp_left (hk.fderiv ℝ)
    (g := fun l : G →L[ℝ] A => l.comp T) (by rfl)
  have cr : Continuous R := (sk.continuous_fderiv one_ne_zero).clm_comp continuous_const
  apply M.congr_fderiv
  ext v
  change (Y ⋆[L.precompR (ℝ × G), μ] fun x : G => fderiv ℝ ↿g (0,x)) p (I v) =
    (Y ⋆[L.precompR G,μ] fderiv ℝ K) p v
  simp_rw [eq]
  rw [convolution_precompR_apply L hy cp cr,
      convolution_precompR_apply L hy (hk.fderiv ℝ) (sk.continuous_fderiv one_ne_zero)]
  rfl



theorem jets (L : E →L[ℝ] A →L[ℝ] F) (hy : LocallyIntegrable Y μ)
    (hk : HasCompactSupport K) (sk : ContDiff ℝ 2 K) (p v w : G) :
    ContDiff ℝ 2 (Y ⋆[L,μ] K) ∧
    fderiv ℝ (Y ⋆[L,μ] K) p v = (Y ⋆[L,μ] fun x => fderiv ℝ K x v) p ∧
    fderiv ℝ (fderiv ℝ (Y ⋆[L,μ] K)) p w v =
      (Y ⋆[L,μ] fun x => fderiv ℝ (fderiv ℝ K) x w v) p := by
  have sk' : ContDiff ℝ 1 (fderiv ℝ K) := sk.fderiv_right (by norm_num)
  have F1 : fderiv ℝ (Y ⋆[L,μ] K) = Y ⋆[L.precompR G, μ] fderiv ℝ K :=
    funext fun x => (derivative L hy hk (sk.of_le (by norm_num)) x).fderiv
  refine ⟨hk.contDiff_convolution_right (n := 2) L hy sk,?_,?_⟩
  · rw [F1,convolution_precompR_apply L hy (hk.fderiv ℝ) sk'.continuous]
  · rw [F1,(derivative (L.precompR G) hy (hk.fderiv ℝ) sk' p).fderiv,
      convolution_precompR_apply (L.precompR G) hy ((hk.fderiv ℝ).fderiv ℝ)
        (sk'.continuous_fderiv one_ne_zero),
      convolution_precompR_apply L hy ((hk.fderiv ℝ).fderiv_apply ℝ w)
        ((sk'.continuous_fderiv one_ne_zero).clm_apply continuous_const)]

end Thomson.DyadicGeo.SourceKernel

