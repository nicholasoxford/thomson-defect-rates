module

public import GeoGreenReference

@[expose] public section

/-!
# Localize spherical derivative kernels to the chart

Pull the two maps back to the open disk, estimate pair distances there, then
transport the estimate forward. This direction needs no formula for the
inverse chart or a pointwise Jacobian.
-/

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Real

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
  {Y Z : α → Plane} {f g F G : α → ℝ} {C ℓ B A E D J : ℝ}

/-- A signed kernel with zero mass supported in the measured patch. -/
structure Supported (μ : Measure α) (s : Set α) (B : ℝ) (f : α → ℝ) : Prop extends Test μ B f where
  outside : ∀ᵐ x ∂μ, x ∉ s → f x = 0

theorem local_metric (hf : Supported μ s B f) (hg : Supported μ s B g)
    (hF : Supported μ s C F) (hG : Supported μ s C G) (Y : α → Plane) :
    metricDeriv (μ.restrict s) Y f g F G = metricDeriv μ Y f g F G := by
  rw [metricDeriv, metric_localize _ hF.outside hg.outside,
    metric_localize _ hf.outside hG.outside]
  rfl

theorem localized_estimate [IsFiniteMeasure μ] {b : ℝ}
    (hl : 0 < ℓ) (hc : 0 ≤ C) (ha : 0 ≤ A) (he : 0 ≤ E)
    (hy : Moments (μ.restrict s) (fun _ => 1) Y)
    (hz : Moments (μ.restrict s) (fun _ => 1) Z)
    (hf : Supported μ s (C / ℓ^3) f) (hg : Supported μ s (C / ℓ^3) g)
    (hF : Supported μ s (C / ℓ^4) F) (hG : Supported μ s (C / ℓ^4) G)
    (h : PairCost (μ.restrict s) Y Z (D * (ℓ^4 * E + ℓ^8)))
    (base : |metric μ Z f g - b| + ℓ * |metricDeriv μ Z f g F G| ≤ A * ℓ^2) :
    |metric μ Y f g - b| + ℓ * |metricDeriv μ Y f g F G| ≤
      (3/2 * C^2 * D + A) * (ℓ^2 + E / ℓ^2) := by
  have t := metric_estimate (b := b) hl hc ha he hy hz (hf.toTest.localize hf.outside)
    (hg.toTest.localize hg.outside) (hF.toTest.localize hF.outside)
    (hG.toTest.localize hG.outside) h
  rw [metric_localize Z hf.outside hg.outside, local_metric hf hg hF hG Z,
    metric_localize Y hf.outside hg.outside, local_metric hf hg hF hG Y] at t
  exact t base

variable {φ : Plane → α} {ν : Measure Plane}

theorem moment_map (hφ : MeasurableEmbedding φ)
    (hy : Moments ν (fun _ => 1) (Y ∘ φ)) : Moments (ν.map φ) (fun _ => 1) Y :=
  ⟨hφ.integrable_map_iff.mpr hy.mass, hφ.integrable_map_iff.mpr hy.x,
    hφ.integrable_map_iff.mpr hy.y, hφ.integrable_map_iff.mpr hy.second⟩

theorem PairCost.push [SFinite ν] (hφ : MeasurableEmbedding φ)
    (h : PairCost ν (Y ∘ φ) (Z ∘ φ) B) : PairCost (ν.map φ) Y Z B := by
  constructor
  · rw [Measure.map_prod_map _ _ hφ.measurable hφ.measurable,
      (hφ.prodMap hφ).integrable_map_iff]
    exact h.int
  · rw [Measure.map_prod_map _ _ hφ.measurable hφ.measurable, (hφ.prodMap hφ).integral_map]
    exact h.bound

variable {K : ℝ≥0} {δ : Plane → ℝ}

theorem chart_comparison [IsFiniteMeasure μ] (hl : 0 < ℓ) (he : 0 ≤ E) (hj : 0 ≤ J)
    (hφ : MeasurableEmbedding φ)
    (hm : μ ≤ ENNReal.ofReal J • (volume.restrict (interior ℓ)).map φ)
    (hy : LipschitzOnWith K (Y ∘ φ) (interior (2*ℓ)))
    (hz : Z ∘ φ = reference)
    (hi : IntegrableOn δ (interior (2*ℓ)))
    (hn : 0 ≤ᵐ[volume.restrict (interior (2*ℓ))] δ)
    (hd : ∀ᵐ x ∂volume.restrict (interior (2*ℓ)), 1 - δ x ≤ area (Y ∘ φ) x)
    (hv : ∀ᵐ x ∂volume.restrict (interior (2*ℓ)), ∀ v,
      sq (fderiv ℝ (Y ∘ φ) x v) ≤ (1 + δ x) * sq v)
    (cost : (∫ x in interior (2*ℓ), δ x) ≤ D * (E + ℓ^4)) :
    Moments μ (fun _ => 1) Y ∧ Moments μ (fun _ => 1) Z ∧
      PairCost μ Y Z (referenceConstant J D * (ℓ^4 * E + ℓ^8)) := by
  let _ := interior_finite hl
  obtain ⟨a,b,c⟩ := source_comparison (μ := volume.restrict (interior ℓ))
    hl he (show (0:ℝ) ≤ 1 from zero_le_one) (by simp) hy hi hn hd hv cost
  rw [← hz] at b c
  refine ⟨transport_moments hm (moment_map hφ a), transport_moments hm (moment_map hφ b), ?_⟩
  apply ((PairCost.push hφ c).transport hm hj).weaken
  unfold referenceConstant
  exact le_of_eq (by ring)

/-- Componentwise smoothed metric estimate for a fixed chart. The map Z is the
orthogonal projection at the pole expressed in the same tangent frame. -/
theorem chart_metric [IsFiniteMeasure μ] {b : ℝ}
    (hl : 0 < ℓ) (hc : 0 ≤ C) (ha : 0 ≤ A) (he : 0 ≤ E) (hj : 0 ≤ J)
    (hφ : MeasurableEmbedding φ)
    (hm : μ.restrict s ≤ ENNReal.ofReal J • (volume.restrict (interior ℓ)).map φ)
    (hy : LipschitzOnWith K (Y ∘ φ) (interior (2*ℓ)))
    (hz : Z ∘ φ = reference)
    (hi : IntegrableOn δ (interior (2*ℓ)))
    (hn : 0 ≤ᵐ[volume.restrict (interior (2*ℓ))] δ)
    (hd : ∀ᵐ x ∂volume.restrict (interior (2*ℓ)), 1 - δ x ≤ area (Y ∘ φ) x)
    (hv : ∀ᵐ x ∂volume.restrict (interior (2*ℓ)), ∀ v,
      sq (fderiv ℝ (Y ∘ φ) x v) ≤ (1 + δ x) * sq v)
    (cost : (∫ x in interior (2*ℓ), δ x) ≤ D * (E + ℓ^4))
    (hf : Supported μ s (C / ℓ^3) f) (hg : Supported μ s (C / ℓ^3) g)
    (hF : Supported μ s (C / ℓ^4) F) (hG : Supported μ s (C / ℓ^4) G)
    (base : |metric μ Z f g - b| + ℓ * |metricDeriv μ Z f g F G| ≤ A * ℓ^2) :
    |metric μ Y f g - b| + ℓ * |metricDeriv μ Y f g F G| ≤
      (3/2 * C^2 * referenceConstant J D + A) * (ℓ^2 + E / ℓ^2) := by
  obtain ⟨a,b',c⟩ := chart_comparison hl he hj hφ hm hy hz hi hn hd hv cost
  exact localized_estimate hl hc ha he a b' hf hg hF hG c base

end Thomson.DyadicGeo.DiskMoment.Green

#print axioms Thomson.DyadicGeo.DiskMoment.Green.chart_metric
