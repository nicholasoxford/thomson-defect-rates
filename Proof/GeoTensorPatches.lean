module

public import GeoGlobalTensor
public import GeoStretchSizes

@[expose] public section

/-! # Local representatives of the global tensor and their supports -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

open Real RadialStars ShellField

variable {n : ℕ} {g : Ground n} {t z B C H θ : ℝ} {j i : ℕ}
    {p o : Center} {A : CleanAtlas g t C} {Y : Development}

theorem ScaleData.vacant (s : ScaleData g t z j B)
    (hi : Active false z j (clearance g t p.val) i) (empty : ¬((s.maps A).maps p).Nonempty)
    (a : Fin 3 × Fin 3) : (s.maps A).tensor a =ᶠ[𝓝 p] fun _ => 0 := by
  have eq (q : Center) : ((s.maps A).maps q).Nonempty ↔ q ∈ domain g t z :=
    atlasMaps_cover A _ _ s.base q
  have low : z ≤ radius z i := by
    simpa only [radius,pow_zero,one_mul] using rmono s.pos (Nat.zero_le i)
  have inside : z/2 < clearance g t p.val := by
    linarith only [(field_scale hi s.pos).1,low,s.pos]
  filter_upwards [domain_constant s.pos s.base s.population s.spacing_le
    (s.tol_le.le.trans (by norm_num)) inside] with q hq
  have no : ¬((s.maps A).maps q).Nonempty :=
    fun h => empty ((eq p).mpr (hq.mp ((eq q).mp h)))
  rw [MapFamily.tensor,dite_eq_right no]

theorem ScaleData.collar_cut (s : ScaleData g t z j B)
    (c : Collar g t H θ o) (hs : 2*z ≤ H*h n/2) (u : ℝ) :
    cut (clearance g t) z =ᶠ[𝓝 (latitude o (cos θ) u).val] fun _ => 1 := by
  have r : z ≤ 1/8 := by
    simpa only [radius,pow_zero,one_mul] using (rmono s.pos (Nat.zero_le j)).trans s.top
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_left
    (by linarith only [hs,s.pos] : 0 ≤ H*h n) (h_pos s.population)
  exact cut_on (clearance_lip g t) s.pos (by linarith only [r])
    (collar_clear c s.population hh (by linarith only [r]) hs
      (latitude_height o ⟨neg_one_le_cos θ,cos_le_one θ⟩ u))

theorem ScaleData.positive_near (s : ScaleData g t z j B)
    (h : Y ∈ (s.positive A o θ).maps p) (a) :
    (s.maps A).tensor a =ᶠ[𝓝 p] fun q => Frame.raw Y a q.val :=
  MapFamily.tensor_positive (G := s.maps A) (cx := latitudeX_cont o θ)
    (cv := latitudeY_cont o θ) h a

end Thomson.DyadicGeo.ShellMix

