module

public import GeoTangentKernel

@[expose] public section

/-! # Both spherical derivative kernels have zero mass -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Filter Topology Spherical RoundCenter
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def first (K : Point → ℝ) (p v : Point) (q : Center) : ℝ :=
  fderiv ℝ K (p-q.val) v

def second (K : Point → ℝ) (p w v : Point) (q : Center) : ℝ :=
  fderiv ℝ (fderiv ℝ K) (p-q.val) w v - ⟪w,v⟫ * first K p p q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Point → E} {K : Point → ℝ} {p v w : Point}

theorem derivatives (hy : Integrable (fun q : Center => Y q.val) round)
    (hk : HasCompactSupport K) (sk : ContDiff ℝ 2 K) (hp : ‖p‖ = 1)
    (hv : ⟪p,v⟫ = 0) (hw : ⟪p,w⟫ = 0) :
    fderiv ℝ (average Y K ∘ normalizeRay) p v =
      (∫ q : Center, first K p v q • Y q.val ∂round) ∧
    fderiv ℝ (fderiv ℝ (average Y K ∘ normalizeRay)) p w v =
      (∫ q : Center, second K p w v q • Y q.val ∂round) := by
  obtain ⟨sf,d1,d2⟩ := round_jets hy hk sk p v w
  have d0 := (round_jets hy hk sk p p w).2.1
  refine ⟨(radial_first sf hp hv).trans d1,?_⟩
  let : CompactSpace Center := compact_sphere
  have arg : Continuous (fun q : Center => p-q.val) := continuous_const.sub continuous_subtype_val
  have sk' : ContDiff ℝ 1 (fderiv ℝ K) := sk.fderiv_right (by norm_num)
  have c1 : Continuous (first K p p) := (sk'.continuous.comp arg).clm_apply continuous_const
  have c2 : Continuous (fun q : Center => fderiv ℝ (fderiv ℝ K) (p-q.val) w v) :=
    (((sk'.continuous_fderiv one_ne_zero).comp arg).clm_apply continuous_const).clm_apply
      continuous_const
  have i1 := hy.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    ((continuous_const (y := ⟪w,v⟫)).mul c1) (HasCompactSupport.of_compactSpace _)
  have i2 := hy.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    c2 (HasCompactSupport.of_compactSpace _)
  rw [radial_second sf hp hv hw,d2,d0,← integral_smul]
  unfold second
  simp_rw [sub_smul]
  simp only [Pi.mul_apply] at i1
  rw [integral_sub i2 i1]
  simp only [first,mul_smul]



theorem zero_mass (hk : HasCompactSupport K) (sk : ContDiff ℝ 2 K)
    (mass : ∀ z : Center, (∫ q : Center, K (z.val-q.val) ∂round) = 1) (hp : ‖p‖ = 1)
    (hv : ⟪p,v⟫ = 0) (hw : ⟪p,w⟫ = 0) :
    (∫ q, first K p v q ∂round) = 0 ∧ (∫ q, second K p w v q ∂round) = 0 := by
  have pos : 0 < ‖p‖ := by rw [hp]; exact zero_lt_one
  have eq : (average (fun _ => (1:ℝ)) K ∘ normalizeRay) =ᶠ[𝓝 p] fun _ => (1:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds pos)] with z hz
    simpa only [Function.comp_apply,average,smul_eq_mul,mul_one] using
      mass ⟨normalizeRay z,normalizeRay_unit hz⟩
  have a := derivatives (Y := fun _ => (1:ℝ)) (integrable_const _) hk sk hp hv hw
  rw [eq.fderiv_eq,(eq.fderiv (𝕜 := ℝ)).fderiv_eq] at a
  simpa [eq_comm] using a

end Thomson.DyadicGeo.SourceKernel

