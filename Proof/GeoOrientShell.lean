module

public import GeoPositiveCharts
public import GeoMixSmall
public import GeoMixPatchMetric
public import GeoSpinExtension

@[expose] public section

/-! # A family with the prescribed sign at every point of each collar circle -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

open Real RadialStars

variable {n : ℕ} {g : Ground n} {t z B C H θ : ℝ} {j : ℕ}
    {p o : Center} {A : CleanAtlas g t C} {Y : Development}

theorem latitudeX_cont (o : Center) (θ : ℝ) : Continuous (latitudeX o θ) :=
  (continuous_const (y := (sin θ)⁻¹)).smul (((continuous_const (y := cos θ)).smul (continuous_subtype_val (p := fun x : Point => ‖x‖ = 1))).sub (continuous_const (y := o.val)))

theorem latitudeY_cont (o : Center) (θ : ℝ) : Continuous (latitudeY o θ) :=
  (continuous_const (y := (sin θ)⁻¹)).smul ((latitudeAxis o).symm.continuous.comp
    ((generator_smooth (n := 1) 1).continuous.comp
    ((latitudeAxis o).continuous.comp continuous_subtype_val)))

def ScaleData.maps (s : ScaleData g t z j B) (A : CleanAtlas g t C) : MapFamily :=
  atlasMaps A s.pos (s.top.trans (by norm_num))

def ScaleData.positive (s : ScaleData g t z j B) (A : CleanAtlas g t C)
    (o : Center) (θ : ℝ) : MapFamily :=
  (s.maps A).positiveMaps (latitudeX_cont o θ) (latitudeY_cont o θ)

theorem ScaleData.maps_metric (s : ScaleData g t z j B) (est : ControlsMix B)
    (pair : A.PairControl) (hy : Y ∈ (s.maps A).maps p) {m : Bool} {i : ℕ}
    (hi : Active m z j (clearance g t p.val) i) :
    LocalMetric Y p (radius z i) (B * √(aver g t (radius z i) p)) :=
  atlasMaps_metric est pair s.population s.tol.le
    (by linarith only [s.base,h_pos s.population]) s.top hy hi

theorem ScaleData.maps_some (s : ScaleData g t z j B) (est : ControlsMix B)
    (pair : A.PairControl) (hy : Y ∈ (s.maps A).maps p) :
    ∃ i ≤ j, LocalMetric Y p (radius z i) (B * √(aver g t (radius z i) p)) :=
  atlasMaps_metric_some est pair s.population s.tol.le
    (by linarith only [s.base,h_pos s.population]) s.top hy


theorem ScaleData.positive_cover (s : ScaleData g t z j B) (est : ControlsMix B)
    (pair : A.PairControl) (c : Collar g t H θ o) (hs : 2*z ≤ H*h n/2)
    (hθ : 0 < sin θ) (u : ℝ) :
    ∃ Y ∈ (s.positive A o θ).maps (latitude o (cos θ) u),
      orientation Y (latitude o (cos θ) u).val (colat o θ u) (east o u) := by
  let q := latitude o (cos θ) u
  have on : inner ℝ o.val q.val = cos θ :=
    latitude_height o ⟨neg_one_le_cos θ,cos_le_one θ⟩ u
  have r : z ≤ 1/8 := by
    simpa only [radius,pow_zero,one_mul] using (rmono s.pos (Nat.zero_le j)).trans s.top
  have inside := collar_domain c s.pos (by linarith only [r]) hs on
  have a : ((s.maps A).maps q).Nonempty :=
    (atlasMaps_cover A _ _ s.base q).mpr inside
  obtain ⟨Y,hy⟩ := a
  obtain ⟨i,hi,b⟩ := s.maps_some est pair hy
  have e : TangentBasis q (latitudeX o θ q) (latitudeY o θ q) := by
    unfold q
    rw [latitudeX_eq o hθ,latitudeY_eq o hθ]
    exact latitude_basis o hθ u
  obtain ⟨Z,hz⟩ := (s.maps A).positive_cover (latitudeX_cont o θ) (latitudeY_cont o θ)
    hy b (rpos s.pos i).le ((s.small i hi q).trans (by norm_num)) e
  refine ⟨Z,hz,?_⟩
  have pos := (((s.maps A).mem_positive _ _).mp hz).1
  unfold q at pos
  rwa [latitudeX_eq o hθ,latitudeY_eq o hθ] at pos

end Thomson.DyadicGeo.ShellMix

