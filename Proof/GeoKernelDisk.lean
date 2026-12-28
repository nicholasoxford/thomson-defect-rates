module

public import GeoGreenSky
public import GeoFixedEstimate

@[expose] public section

/-! # The local smoothing theorem on a spherical patch

There is no pair estimate, moment, kernel, or boundary identity to supply.
The input is a single integrable extension and the local differential
inequalities. The constant is independent of its Lipschitz constant.
-/
noncomputable section
namespace Thomson.DyadicGeo.Gnomonic
open MeasureTheory Filter Metric Spherical RoundCenter DiskMoment SourceKernel
open scoped Topology NNReal RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem fixed_disk :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → 2*r ≤ 1 →
    ∀ {o : Center} (F : Gnomonic o) (Y : Development) (δ : DiskMoment.Plane → ℝ) {K : ℝ≥0},
    Integrable (fun q : Center => Y q.val) round →
    LipschitzOnWith K (values Y ∘ F.sky) (Green.interior (4*r)) →
    IntegrableOn δ (Green.interior (4*r)) →
    0 ≤ᵐ[volume.restrict (Green.interior (4*r))] δ →
    (∀ᵐ x ∂volume.restrict (Green.interior (4*r)),
      1 - δ x ≤ Green.area (values Y ∘ F.sky) x) →
    (∀ᵐ x ∂volume.restrict (Green.interior (4*r)), ∀ v,
      DiskMoment.sq (fderiv ℝ (values Y ∘ F.sky) x v) ≤ (1 + δ x) * DiskMoment.sq v) →
    MapGerm (smoothed Y r) o.val ∧
    ∀ u v w : Point, ⟪o.val,u⟫ = 0 → ⟪o.val,v⟫ = 0 → ⟪o.val,w⟫ = 0 →
    ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      |coeff (smoothed Y r) o.val u v - ⟪u,v⟫| + r * |change (smoothed Y r) o.val u v w| ≤
        C * (r^2 + (∫ x in Green.interior (4*r), δ x)/r^2) := by
  obtain ⟨C,hc,apply_estimate⟩ := fixed_estimate
  have nn := Green.referenceConstant_nonneg 1 zero_le_one
  refine ⟨C * (256 * Green.referenceConstant 1 1) + 1,by positivity,?_⟩
  intro r hr rs o F Y δ K hy lip hi hn hd hv
  let E := ∫ x in Green.interior (4*r), δ x
  have he : 0 ≤ E := integral_nonneg_of_ae hn
  have eq : 4*r = 2*(2*r) := by ring
  rw [eq] at lip hi hn hd hv
  have cost : (∫ x in Green.interior (2*(2*r)), δ x) ≤ 1 * (E + (2*r)^4) := by
    rw [←eq,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have a := F.sky_comparison (by positivity) he rs lip hi hn hd hv cost
  obtain ⟨my,mz,compare⟩ := F.bump_comparison he zero_le_one a
  refine ⟨smooth_germ hr o hy,?_⟩
  intro u v w hu hv hw nu nv nw
  exact apply_estimate hr (by linarith only [hr,rs]) he o (closedBall o r) Y F.screen
    (fun q hq => mem_closedBall.mpr (by rw [dist_comm]; exact hq))
    hy my mz compare F.screen_zero u v w hu hv hw nu nv nw (F.screen_dot hu)

end Thomson.DyadicGeo.Gnomonic

