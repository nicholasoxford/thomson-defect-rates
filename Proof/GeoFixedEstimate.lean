module

public import GeoKernelBase

@[expose] public section

/-! # A fixed-radius, local estimate for derivatives of the actual smoothed map -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Spherical RoundCenter DiskMoment.Green
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem metric_identity {r : ℝ} {p : Center} {s : Set Center} {Y : Development} {u v w : Point}
    (hr : 0 < r) (cover : ∀ q : Center, dist p.val q.val ≤ r → q ∈ s)
    (hy : Integrable (fun q : Center => Y q.val) round) (hu : ⟪p.val,u⟫ = 0)
    (hv : ⟪p.val,v⟫ = 0) (hw : ⟪p.val,w⟫ = 0) :
    coeff (smoothed Y r) p.val u v =
      metric (round.restrict s) (values Y) (first (bump r) p.val u) (first (bump r) p.val v) ∧
    change (smoothed Y r) p.val u v w =
      metricDeriv (round.restrict s) (values Y) (first (bump r) p.val u) (first (bump r) p.val v)
        (second (bump r) p.val w u) (second (bump r) p.val w v) := by
  obtain ⟨a,b⟩ := actual_moments hr cover hy hu hw
  obtain ⟨c,d⟩ := actual_moments hr cover hy hv hw
  rw [coeff,change,a,b,c,d]
  exact ⟨rfl,rfl⟩

theorem fixed_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ {r E D : ℝ}, 0 < r → r ≤ 1 → 0 ≤ E →
    ∀ (p : Center) (s : Set Center) (Y : Development) (Z : Point →L[ℝ] ℂ),
    (∀ q : Center, dist p.val q.val ≤ r → q ∈ s) →
    Integrable (fun q : Center => Y q.val) round →
    DiskMoment.Moments (round.restrict s) (fun _ => 1) (values Y) →
    DiskMoment.Moments (round.restrict s) (fun _ => 1) (values Z) →
    PairCost (round.restrict s) (values Y) (values Z) (D * (r^4 * E + r^8)) →
    Z p.val = 0 → ∀ u v w : Point, ⟪p.val,u⟫ = 0 → ⟪p.val,v⟫ = 0 → ⟪p.val,w⟫ = 0 →
      ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → DiskMoment.dot (vec (Z u)) (vec (Z v)) = ⟪u,v⟫ →
      |coeff (smoothed Y r) p.val u v - ⟪u,v⟫| + r * |change (smoothed Y r) p.val u v w| ≤
        (C * D + 1) * (r^2 + E/r^2) := by

  obtain ⟨C,hc,test⟩ := localized_tests
  refine ⟨3/2*C^2, by positivity,?_⟩
  intro r E D hr rs he p s Y Z cover hy my mz cost hz u v w hu hv hw nu nv nw base
  have iz : Integrable (fun q : Center => Z q.val) round := by
    let : CompactSpace Center := compact_sphere
    exact (show Continuous (fun q : Center => Z q.val) from Z.continuous.comp
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨f,F⟩ := test hr rs p cover u w nu nw hu hw
  obtain ⟨g,G⟩ := test hr rs p cover v w nv nw hv hw
  obtain ⟨cy,dy⟩ := metric_identity hr cover hy hu hv hw
  obtain ⟨cz,dz⟩ := metric_identity hr cover iz hu hv hw
  have e := reference_error hr rs hz hu hv hw nu nv base
  rw [cz,dz] at e
  rw [cy,dy]
  exact metric_estimate hr hc.le zero_le_one he my mz f g F G cost e

end Thomson.DyadicGeo.SourceKernel

