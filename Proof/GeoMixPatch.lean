module

public import GeoMixPatchRoom
public import GeoChartMap

@[expose] public section

/-!
# A compatible map family covering the anchored clear region

A single atlas motion works on each overlap, at every point and scale
admitted by both patches. No orientation choice has been made here.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct RadialStars Spherical FineStar

variable {n : ℕ} {g : Ground n} {z t C : ℝ} {j : ℕ} {p : Center}

def develop (A : CleanAtlas g t C) (z : ℝ) (j : ℕ) (d : CleanCap g t) :=
  mix (clearance g t) z j (A.source d)

theorem patch_motion (A : CleanAtlas g t C) (hz : 0 < z) (top : radius z j ≤ 1)
    (d e : CleanCap g t) : ∃ T : SixthMotion, ∀ p : Center,
    (∀ k ∈ indices true z j (clearance g t p.val), d.fits p (4 * testWidth z k)) →
    (∀ k ∈ indices true z j (clearance g t p.val), e.fits p (4 * testWidth z k)) →
    develop A z j d =ᶠ[𝓝 p.val] fun x => T.act (develop A z j e x) := by
  obtain ⟨T,m⟩ := A.move d e
  refine ⟨T,?_⟩
  intro p hd he
  apply mix_motion (clearance_lip g t) hz top T
  intro k hk
  have small := (width_le hz (mem_indices.mp hk).1).trans top
  have lt : width z k < 4 * testWidth z k := by
    unfold width testWidth
    linarith only [rpos hz k]
  exact m p (width_pos hz k) (small.trans (by norm_num)) lt (hd k hk) (he k hk)

theorem room_motion (A : CleanAtlas g t C) (hz : 0 < z) (top : radius z j ≤ 1)
    (d e : CleanCap g t) : ∃ T : SixthMotion, ∀ p : Center, room z j d p → room z j e p →
    develop A z j d =ᶠ[𝓝 p.val] fun x => T.act (develop A z j e x) := by
  obtain ⟨T,m⟩ := patch_motion A hz top d e
  exact ⟨T,fun p hd he => m p (fun _ hk => hd.fits hz (mem_indices.mp hk))
    (fun _ hk => he.fits hz (mem_indices.mp hk))⟩

def atlasMaps (A : CleanAtlas g t C) (hz : 0 < z) (top : radius z j ≤ 1) : MapFamily where
  maps p := {Y | p ∈ domain g t z ∧ ∃ d : CleanCap g t, room z j d p ∧ Y = develop A z j d}
  regular := by
    rintro p _ ⟨_,d,_,rfl⟩
    exact mix_germ (clearance_lip g t) hz (A.finite d) j p
  compatible := by
    rintro p _ _ ⟨_,d,hd,rfl⟩ ⟨_,e,he,rfl⟩
    obtain ⟨T,m⟩ := room_motion A hz top d e
    exact ⟨T.rot,T.offset,T.sixth,m p hd he⟩
  local_chart := by
    rintro p _ ⟨hp,d,hd,rfl⟩
    filter_upwards [domain_near hp,hd.near] with q hq room'
    exact ⟨hq,d,room',rfl⟩

theorem mem_atlasMaps {A : CleanAtlas g t C} {hz : 0 < z} {top : radius z j ≤ 1}
    {Y : Development} : Y ∈ (atlasMaps A hz top).maps p ↔
      p ∈ domain g t z ∧ ∃ d : CleanCap g t, room z j d p ∧ Y = develop A z j d := Iff.rfl

theorem atlasMaps_three {A : CleanAtlas g t C} {hz : 0 < z} {top : radius z j ≤ 1}
    {Y : Development} (hy : Y ∈ (atlasMaps A hz top).maps p) :
    ContDiffAt ℝ 3 Y p.val := by
  obtain ⟨_,d,_,rfl⟩ := mem_atlasMaps.mp hy
  exact mix_three (clearance_lip g t) hz (A.finite d) j p

theorem patch_mem (A : CleanAtlas g t C) (hz : 0 < z) (top : radius z j ≤ 1)
    (base : 32 * h n ≤ z) (hp : p ∈ domain g t z) :
    develop A z j (patch hz base j hp) ∈ (atlasMaps A hz top).maps p :=
  ⟨hp,_,patch_room hz base j hp,rfl⟩

theorem atlasMaps_cover (A : CleanAtlas g t C) (hz : 0 < z) (top : radius z j ≤ 1)
    (base : 32 * h n ≤ z) (p : Center) :
    ((atlasMaps A hz top).maps p).Nonempty ↔ p ∈ domain g t z := by
  constructor
  · rintro ⟨_,h⟩
    exact (mem_atlasMaps.mp h).1
  · exact fun hp => ⟨_,patch_mem A hz top base hp⟩

end Thomson.DyadicGeo.ShellMix
