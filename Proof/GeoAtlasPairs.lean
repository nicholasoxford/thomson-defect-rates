module

public import GeoKernelCaps
public import GeoGreenSky

@[expose] public section

/-!
# Pair control for all averaging radii on the same clean atlas

This stronger estimate allows two *different* derivative tests on the
same source disk. In particular, a sum of normalized smoothing kernels
can be differentiated including derivatives of its weights, before
applying the metric comparison.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Metric Spherical DiskMoment SourceKernel FineStar
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def pairFactor := 256 * Green.referenceConstant 1 288000000

theorem pairFactor_nonneg : 0 ≤ pairFactor :=
  mul_nonneg (by norm_num) (Green.referenceConstant_nonneg 1 (by norm_num))

variable {n : ℕ} {g : Ground n} {t C : ℝ}

def diskIntegral (g : Ground n) (t : ℝ) (p : Center) (r : ℝ) :=
  ∫ q in closedBall p (4*r), strain g t q ∂RoundCenter.round

theorem diskIntegral_nonneg (g : Ground n) (t : ℝ) (p : Center) (r : ℝ) :
    0 ≤ diskIntegral g t p r := integral_nonneg (strain_nonneg g t)

def CleanAtlas.PairControl (A : CleanAtlas g t C) : Prop :=
  ∀ (d : CleanCap g t) {p : Center} (F : Gnomonic p) {r : ℝ}, 0 < r → 4*r ≤ 1 →
    d.fits p (4*r) →
    let μ := RoundCenter.round.restrict (closedBall p r)
    Moments μ (fun _ => 1) (values (A.source d)) ∧
    Moments μ (fun _ => 1) (values F.screen) ∧
    Green.PairCost μ (values (A.source d)) (values F.screen)
      (pairFactor * (r^4 * diskIntegral g t p r + r^8))

theorem clean_pair_family : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (g : Ground n) {t : ℝ},
    0 < n → 0 ≤ t → t < 1/100000 → spacing n ≤ 1/100 → h n ≤ 1/1000 →
    ∃ A : CleanAtlas g t C, A.PairControl := by
  obtain ⟨C,hc,estimate⟩ := controls_caps
  refine ⟨C,hc,?_⟩
  intro n g t hn ht top small hs
  obtain ⟨u,ψ,T,cycles,_,data⟩ := develop_anchored g hn top.le small
  have disks (d : CleanCap g t) := data d.z d.s d.nn d.small d.clear d.anchor
  choose Y cy hY using fun d : CleanCap g t => (disks d).2
  have finite (d) := (hY d).extension_integrable cycles (disks d).1 top small
  refine ⟨⟨fun d => capExtension (Y d),finite,?_,?_⟩,?_⟩
  · intro d p r hr rs fit
    exact estimate (hY d) cycles (disks d).1 ht top small hs hr rs (CleanCap.into fit)
  · intro d e
    exact (hY d).same_motion (hY e) d.z.property e.z.property d.nn d.small e.nn e.small
      (disks d).1 (finite e)
  intro d p F r hr rs fit
  let E := diskIntegral g t p r
  have nn := diskIntegral_nonneg g t p r
  have scale : 4*r = 2*(2*r) := by ring
  obtain ⟨K,_,lip,hi,hn,hd,hv,cost⟩ := (hY d).gnomonic_data cycles (disks d).1 ht top
    small hs F (by positivity) rs (CleanCap.into fit)
  have upper : (∫ x in Green.interior (4*r), F.defect g t (4*r) x) ≤
      288000000 * (E + (2*r)^4) := by
    change _ ≤ 18000000 * (E + (4*r)^4) at cost
    linarith only [cost,show 0 ≤ E from nn]
  rw [scale] at lip hi hn hd hv upper
  exact F.bump_comparison nn (by norm_num : (0:ℝ) ≤ 288000000)
    (F.sky_comparison (Y := capExtension (Y d)) (by positivity) nn (by linarith only [hr,rs])
      lip hi hn hd hv upper)

end Thomson.DyadicGeo
