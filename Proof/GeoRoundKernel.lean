module

public import GeoSourceKernel
public import HeightLaw

@[expose] public section

/-! # Ambient convolutions with the normalized spherical source measure -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory ContinuousLinearMap Spherical RoundCenter
open scoped Convolution
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem embedding : MeasurableEmbedding (fun q : Center => q.val) := by
  have h : Topology.IsClosedEmbedding (fun q : Center => q.val) :=
    (show IsClosed {p : Point | ‖p‖ = 1} from
      isClosed_eq continuous_norm continuous_const).isClosedEmbedding_subtypeVal
  exact h.measurableEmbedding

def source : Measure Point := round.map (fun q : Center => q.val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Point → E} {K : Point → ℝ}

def average (Y : Point → E) (K : Point → ℝ) (p : Point) : E :=
  ∫ q : Center, K (p-q.val) • Y q.val ∂round

theorem push (Y : Point → E) (K : Point → ℝ) :
    average Y K = Y ⋆[(lsmul ℝ ℝ (E := E)).flip,source] K := by
  funext p
  rw [convolution_def,source,embedding.integral_map]
  rfl

theorem round_jets (hy : Integrable (fun q : Center => Y q.val) round)
    (hk : HasCompactSupport K) (sk : ContDiff ℝ 2 K) (p v w : Point) :
    ContDiff ℝ 2 (average Y K) ∧
    fderiv ℝ (average Y K) p v =
      (∫ q : Center, fderiv ℝ K (p-q.val) v • Y q.val ∂round) ∧
    fderiv ℝ (fderiv ℝ (average Y K)) p w v =
      (∫ q : Center, fderiv ℝ (fderiv ℝ K) (p-q.val) w v • Y q.val ∂round) := by
  have yi : Integrable Y source := embedding.integrable_map_iff.mpr hy
  rw [push]
  have h := jets (lsmul ℝ ℝ (E := E)).flip yi.locallyIntegrable hk sk p v w
  exact ⟨h.1,h.2.1.trans (congrFun (push Y _) p).symm,h.2.2.trans (congrFun (push Y _) p).symm⟩

end Thomson.DyadicGeo.SourceKernel

