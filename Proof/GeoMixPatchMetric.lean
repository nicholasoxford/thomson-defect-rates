module

public import GeoMixPatch
public import GeoMixMetric

@[expose] public section

/-!
# Uniform local estimates on the whole covered map family

Every point admits an auxiliary comparison scale. The estimate also
holds at every active field scale at once for every compatible chart.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct Spherical Real

variable {n : ℕ} {g : Ground n} {z t C B : ℝ} {j : ℕ} {p : Center}

theorem active_exists {d : Point → ℝ} (hd : LipschitzWith 1 d) (hz : 0 < z)
    (top : radius z j ≤ 1) (p : Center) : ∃ i, Active true z j (d p.val) i := by
  obtain ⟨i,hi⟩ := Finset.nonempty_of_sum_ne_zero
    ((active_sum hd hz top p).eq_of_nhds.trans_ne one_ne_zero)
  exact ⟨i,mem_indices.mp hi⟩

theorem atlasMaps_metric (controls : ControlsMix B) {A : CleanAtlas g t C} (pair : A.PairControl)
    (hn : 0 < n) (ht : 0 ≤ t) {hz : 0 < z} {top : radius z j ≤ 1}
    (base : 2 * h n ≤ z) (upper : radius z j ≤ 1/8) {Y : Development}
    (hy : Y ∈ (atlasMaps A hz top).maps p)
    {m : Bool} {i : ℕ} (hi : Active m z j (clearance g t p.val) i) :
    LocalMetric Y p (radius z i) (B * √(aver g t (radius z i) p)) := by
  obtain ⟨_,d,hd,rfl⟩ := mem_atlasMaps.mp hy
  have low : z ≤ radius z i := by
    simpa only [radius,pow_zero,one_mul] using rmono hz (Nat.zero_le i)
  exact controls pair hn ht d (clearance_lip g t) hz top hi (base.trans low)
    ((rmono hz hi.1).trans upper) (hd.fits hz hi)

theorem atlasMaps_metric_some (controls : ControlsMix B) {A : CleanAtlas g t C}
    (pair : A.PairControl) (hn : 0 < n) (ht : 0 ≤ t) {hz : 0 < z} {top : radius z j ≤ 1}
    (base : 2 * h n ≤ z) (upper : radius z j ≤ 1/8) {Y : Development}
    (hy : Y ∈ (atlasMaps A hz top).maps p) :
    ∃ i ≤ j, LocalMetric Y p (radius z i) (B * √(aver g t (radius z i) p)) := by
  obtain ⟨i,hi⟩ := active_exists (clearance_lip g t) hz top p
  exact ⟨i,hi.1,atlasMaps_metric controls pair hn ht base upper hy hi⟩

end Thomson.DyadicGeo.ShellMix
