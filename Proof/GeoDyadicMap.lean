module

public import GeoDyadicBounds
public import GeoDyadicDistance
public import GeoKernelMotion

@[expose] public section

/-!
# A dyadically blended local development

All differentiated maps hold the source chart fixed. The same rigid motion
works at all active scales, so the unit mass of the auxiliary weights preserves
the chart transition even on a neighborhood of a change of active indices.
-/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open Filter Topology StrainProduct MeasureTheory Spherical RoundCenter SourceKernel FineStar
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def width (z : ℝ) (i : ℕ) := radius z i / 1024
def testWidth (z : ℝ) (i : ℕ) := radius z i / 512

def mix (d : Point → ℝ) (z : ℝ) (j : ℕ) (Y : Development) : Development :=
  fun x => ∑ i ∈ Finset.range (j+1), auxiliary d z j i x • smoothed Y (width z i) x

variable {d : Point → ℝ} {z D : ℝ} {i k j : ℕ} {p : Center} {Y Z : Development}

theorem width_pos (hz : 0 < z) (k : ℕ) : 0 < width z k :=
  div_pos (rpos hz k) (by norm_num)

theorem width_bounds (hz : 0 < z) (hi : Active false z j D i)
    (hk : k ∈ indices true z j D) :
    testWidth z i / 4 ≤ width z k ∧ width z k ≤ testWidth z i := by
  obtain ⟨a,b⟩ := hi.ratio (mem_indices.mp hk) hz
  unfold testWidth width
  constructor <;> linarith only [a,b]

theorem width_room {n : ℕ} {g : Ground n} {t : ℝ}
    (hz : 0 < z) (inner : z/2 < clearance g t p.val)
    (hi : Active true z j (clearance g t p.val) i) :
    4 * testWidth z i < chartRadius g t z j p := by
  unfold testWidth
  linarith only [chart_room hz inner hi, rpos hz i]

theorem mix_three (hd : LipschitzWith 1 d) (hz : 0 < z)
    (hy : Integrable (fun q : Center => Y q.val) round) (j : ℕ) (p : Center) :
    ContDiffAt ℝ 3 (mix d z j Y) p.val := by
  unfold mix
  exact ContDiffAt.sum (f := fun i x => auxiliary d z j i x • smoothed Y (width z i) x)
    fun i _ => (weight_three true hd hz j i p).smul (average_ray_three hy (width_pos hz i) p)

theorem mix_germ (hd : LipschitzWith 1 d) (hz : 0 < z)
    (hy : Integrable (fun q : Center => Y q.val) round) (j : ℕ) (p : Center) :
    MapGerm (mix d z j Y) p.val := by
  refine ⟨(mix_three hd hz hy j p).of_le (by norm_num),?_⟩
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with s hs
  have e : normalizeRay (s • p.val) = normalizeRay p.val := by
    simp only [normalizeRay,norm_smul,p.property,mul_one,Real.norm_of_nonneg hs.le,
      smul_smul,inv_mul_cancel₀ hs.ne',inv_one]
  unfold mix
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold auxiliary
  rw [weight_radial true d z j i p hs]
  simp only [smoothed,Function.comp_apply,e]

theorem mix_active (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (p : Center) (Y : Development) :
    mix d z j Y =ᶠ[𝓝 p.val]
      fun x => ∑ i ∈ indices true z j (d p.val),
        auxiliary d z j i x • smoothed Y (width z i) x :=
  sum_active true hd hz ht p (fun i => smoothed Y (width z i))

theorem mix_motion (hd : LipschitzWith 1 d) (hz : 0 < z) (ht : radius z j ≤ 1)
    (T : SixthMotion) (agree : ∀ i ∈ indices true z j (d p.val),
      smoothed Y (width z i) =ᶠ[𝓝 p.val] fun x => T.act (smoothed Z (width z i) x)) :
    mix d z j Y =ᶠ[𝓝 p.val] fun x => T.act (mix d z j Z x) := by
  let s := indices true z j (d p.val)
  have ev : ∀ᶠ x in 𝓝 p.val, ∀ i ∈ s,
      smoothed Y (width z i) x = T.act (smoothed Z (width z i) x) :=
    (eventually_all_finset s).mpr agree
  filter_upwards [ev,mix_active hd hz ht p Y,mix_active hd hz ht p Z,
    active_sum hd hz ht p] with x hx hy hz' hu
  have part (i : ℕ) (hi : i ∈ s) :
      auxiliary d z j i x • smoothed Y (width z i) x =
      T.rot * (auxiliary d z j i x • smoothed Z (width z i) x) +
        auxiliary d z j i x • T.offset := by
    rw [hx i hi, SixthMotion.act, smul_add, mul_smul_comm]
  rw [hy,hz', Finset.sum_congr rfl part,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_smul, hu, one_smul]
  rfl

end Thomson.DyadicGeo.ShellMix
