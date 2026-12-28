module

public import GeoBumpReference
public import GeoGreenTransfer

@[expose] public section

/-!
# Signed tests for the weighted disk estimate
The source measure may be restricted to any set containing the chord support.
-/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Filter Topology Spherical RoundCenter DiskMoment.Green
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {r : ℝ} {p : Center} {v w : Point} {s : Set Center} {Y : Development}

theorem continuous_tests (r : ℝ) (p w v : Point) :
    Continuous (first (bump r) p v) ∧ Continuous (second (bump r) p w v) := by
  have arg : Continuous (fun q : Center => p-q.val) := continuous_const.sub continuous_subtype_val
  have d := (bump_smooth r).fderiv_right (m := 1) (by norm_num)
  have one (x : Point) : Continuous (first (bump r) p x) :=
    (d.continuous.comp arg).clm_apply continuous_const
  exact ⟨one _,((((d.continuous_fderiv one_ne_zero).comp arg).clm_apply continuous_const).clm_apply
    continuous_const).sub (continuous_const.mul (one _))⟩

theorem localized_tests :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ (p : Center) {s : Set Center},
      (∀ q : Center, dist p.val q.val ≤ r → q ∈ s) → ∀ v w : Point,
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ⟪p.val,v⟫ = 0 → ⟪p.val,w⟫ = 0 →
      Test (round.restrict s) (C/r^3) (first (bump r) p.val v) ∧
      Test (round.restrict s) (C/r^4) (second (bump r) p.val w v) := by
  obtain ⟨C,c,b⟩ := tangent_bounds
  refine ⟨C,c,?_⟩
  intro r hr rs p s cover v w nv nw hv hw
  have z := bump_zero_mass hr (rs.trans (by norm_num)) p.property hv hw
  have on := continuous_tests r p.val w v
  have aux (q : Center) (hq : q ∉ s) :=
    support hr w v (lt_of_not_ge (fun u => hq (cover q u)))
  constructor
  · refine Test.localize ⟨on.1.aestronglyMeasurable,?_,z.1⟩ (ae_of_all _ fun q hq =>
      (aux q hq).2.1)
    exact ae_of_all _ fun q => (b hr rs p w v nw nv q).1
  · refine Test.localize ⟨on.2.aestronglyMeasurable,?_,z.2⟩ (ae_of_all _ fun q hq =>
      (aux q hq).2.2)
    exact ae_of_all _ fun q => (b hr rs p w v nw nv q).2

def vec (u : ℂ) : DiskMoment.Plane := (u.re,u.im)
def values (Y : Development) (q : Center) : DiskMoment.Plane := vec (Y q.val)
def smoothed (Y : Development) (r : ℝ) : Development := average Y (bump r) ∘ normalizeRay

theorem smooth_germ (hr : 0 < r) (p : Center)
    (hy : Integrable (fun q : Center => Y q.val) round) :
    MapGerm (smoothed Y r) p.val :=
  radial_germ (round_jets hy (bump_compact hr) (bump_smooth r) p.val 0 0).1 p.property

end Thomson.DyadicGeo.SourceKernel

