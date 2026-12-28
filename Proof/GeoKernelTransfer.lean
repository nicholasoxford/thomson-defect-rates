module

public import GeoWeightedKernel

@[expose] public section

/-! # Fixed-radius spherical estimates in terms of local pair distortion -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Filter Topology Spherical RoundCenter DiskMoment.Green
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {r : ℝ} {p : Center} {v w : Point} {s : Set Center} {Y : Development}

theorem vec_integral (hy : Integrable (fun q : Center => Y q.val) round)
    {f : Center → ℝ} (hf : Continuous f) (off : ∀ q ∉ s, f q = 0) :
    vec (∫ q : Center, f q • Y q.val ∂round) =
      DiskMoment.moment (round.restrict s) f (values Y) := by
  let : CompactSpace Center := compact_sphere
  have hi := hy.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hf
    (HasCompactSupport.of_compactSpace _)
  rw [moment_localize (values Y) (ae_of_all _ off)]
  apply Prod.ext
  · simpa only [map_smul,smul_eq_mul] using!
      (Complex.reCLM.integral_comp_comm hi).symm
  · simpa only [map_smul,smul_eq_mul] using!
      (Complex.imCLM.integral_comp_comm hi).symm

theorem actual_moments (hr : 0 < r) (cover : ∀ q : Center, dist p.val q.val ≤ r → q ∈ s)
    (hy : Integrable (fun q : Center => Y q.val) round) (hv : ⟪p.val,v⟫ = 0)
    (hw : ⟪p.val,w⟫ = 0) :
    vec (fderiv ℝ (smoothed Y r) p.val v) =
      DiskMoment.moment (round.restrict s) (first (bump r) p.val v) (values Y) ∧
    vec (fderiv ℝ (fderiv ℝ (smoothed Y r)) p.val w v) =
      DiskMoment.moment (round.restrict s) (second (bump r) p.val w v) (values Y) := by
  obtain ⟨h1,h2⟩ := derivatives hy (bump_compact hr) (bump_smooth r) p.property hv hw
  obtain ⟨c1,c2⟩ := continuous_tests r p.val w v
  have out (q : Center) (hq : q ∉ s) :=
    support hr w v (lt_of_not_ge (fun h => hq (cover q h)))
  rw [smoothed,h1,h2]
  exact ⟨vec_integral hy c1 (fun q hq => (out q hq).2.1),
    vec_integral hy c2 (fun q hq => (out q hq).2.2)⟩

def coeff (Y : Development) (x u v : Point) :=
  DiskMoment.dot (vec (fderiv ℝ Y x u)) (vec (fderiv ℝ Y x v))

def change (Y : Development) (x u v w : Point) :=
  DiskMoment.dot (vec (fderiv ℝ (fderiv ℝ Y) x w u)) (vec (fderiv ℝ Y x v)) +
  DiskMoment.dot (vec (fderiv ℝ Y x u)) (vec (fderiv ℝ (fderiv ℝ Y) x w v))

end Thomson.DyadicGeo.SourceKernel

