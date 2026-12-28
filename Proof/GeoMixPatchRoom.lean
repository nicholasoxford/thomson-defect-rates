module

public import GeoMixPatchDomain
public import GeoMixRefWidth
public import GeoKernelCaps

@[expose] public section

/-!
# Patches admitting every required shell at a common point

Use a strict margin depending continuously on the evaluation point. It works
also at the breakpoints where the set of active indices changes.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct RadialStars Spherical FineStar

variable {n : ℕ} {g : Ground n} {z t C : ℝ} {j : ℕ} {p : Center}

def patch (hz : 0 < z) (base : 32 * h n ≤ z) (j : ℕ)
    {p : Center} (hp : p ∈ domain g t z) : CleanCap g t where
  z := p
  s := chartRadius g t z j p
  nn := (chart_bounds hz hp.1 j).1.le
  small := (chart_bounds hz hp.1 j).2
  clear := chart_clear hz base hp.1
  anchor := ⟨p,by rw [dist_self]; exact (chart_bounds hz hp.1 j).1.le,hp.2⟩

def room (z : ℝ) (j : ℕ) (d : CleanCap g t) (p : Center) : Prop :=
  z/2 < clearance g t p.val ∧ dist d.z.val p.val + chartRadius g t z j p/2 < d.s

theorem patch_room (hz : 0 < z) (base : 32 * h n ≤ z) (j : ℕ) (hp : p ∈ domain g t z) :
    room z j (patch hz base j hp) p := by
  refine ⟨hp.1,?_⟩
  change dist p.val p.val + chartRadius g t z j p/2 < chartRadius g t z j p
  rw [dist_self]
  linarith only [(chart_bounds hz hp.1 j).1]

theorem chartRadius_continuous (g : Ground n) (t z : ℝ) (j : ℕ) :
    Continuous (chartRadius g t z j) :=
  (((clearance_lip g t).continuous.comp continuous_subtype_val).min continuous_const).div_const 8

variable {d : CleanCap g t}

theorem room.near (h : room z j d p) : ∀ᶠ q in 𝓝 p, room z j d q := by
  have c : Continuous (fun q : Center => dist d.z.val q.val + chartRadius g t z j q/2) :=
    (continuous_const.dist continuous_subtype_val).add ((chartRadius_continuous g t z j).div_const 2)
  exact (clearance_near h.1).and (c.continuousAt.eventually (gt_mem_nhds h.2))

theorem room.fits (h : room z j d p) (hz : 0 < z) {m : Bool} {i : ℕ}
    (hi : Active m z j (clearance g t p.val) i) : d.fits p (4 * testWidth z i) := by
  unfold CleanCap.fits testWidth
  linarith only [h.2,chart_room hz h.1 hi.aux]

theorem patch_near (hz : 0 < z) (base : 32 * h n ≤ z) (j : ℕ) (hp : p ∈ domain g t z) :
    ∀ᶠ q in 𝓝 p, q ∈ domain g t z ∧ ∀ i ∈ indices true z j (clearance g t q.val),
      (patch hz base j hp).fits q (4 * testWidth z i) := by
  filter_upwards [domain_near hp,(patch_room hz base j hp).near] with q hq h
  exact ⟨hq,fun _ hi => h.fits hz (mem_indices.mp hi)⟩

end Thomson.DyadicGeo.ShellMix
