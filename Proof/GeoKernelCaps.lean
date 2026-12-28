module

public import GeoAlignedKernel

@[expose] public section

/-! # One consistent family of smoothed local developments for a minimizer -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Metric Spherical RoundCenter DiskMoment SourceKernel Filter FineStar Topology RadialStars
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

structure CleanCap {n : ℕ} (g : Ground n) (t : ℝ) where
  z : Center
  s : ℝ
  nn : 0 ≤ s
  small : s ≤ 1
  clear : ∀ q : Center, dist z.val q.val ≤ s →
          ∀ i ∈ marked g.val t, 3*h n ≤ dist (g.val i) q.val
  anchor : ∃ q : Center, dist z.val q.val ≤ s ∧ ∃ i, dist (g.val i) q.val < 7/10*spacing n

variable {n : ℕ} {g : Ground n} {t : ℝ}

def CleanCap.fits (d : CleanCap g t) (p : Center) (a : ℝ) :=
  dist d.z.val p.val + a ≤ d.s

theorem CleanCap.into {d : CleanCap g t} {a : ℝ} {p : Center} (h : d.fits p a)
    (q : Center) (hq : dist p.val q.val ≤ a) : q.val ∈ chordCap d.z.val d.s :=
  ⟨q.property,(dist_triangle _ p.val _).trans ((add_le_add le_rfl hq).trans h)⟩

structure CleanAtlas (g : Ground n) (t C : ℝ) where
  source : CleanCap g t → Development
  finite : ∀ d, Integrable (fun q : Center => source d q.val) round
  control : ∀ (d : CleanCap g t) (p : Center) {r : ℝ}, 0 < r → 4*r ≤ 1 →
    d.fits p (4*r) →
    LocalMetric (smoothed (source d) r) p r (C*diskError g t p r)
  move : ∀ d e : CleanCap g t, ∃ T : SixthMotion, ∀ (p : Center) {r R : ℝ},
    0 < r → r ≤ 2 → r < R → d.fits p R → e.fits p R →
    smoothed (source d) r =ᶠ[𝓝 p.val] fun x => T.act (smoothed (source e) r x)

theorem clean_family : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (g : Ground n) {t : ℝ},
    0 < n → 0 ≤ t → t < 1/100000 → spacing n ≤ 1/100 → h n ≤ 1/1000 →
    Nonempty (CleanAtlas g t C) := by
  obtain ⟨C,hc,estimate⟩ := controls_caps
  refine ⟨C,hc,?_⟩
  intro n g t hn ht top small hs
  obtain ⟨u,ψ,T,cycles,_,data⟩ := develop_anchored g hn top.le small
  have disks (d : CleanCap g t) := data d.z d.s d.nn d.small d.clear d.anchor
  choose Y cy hY using fun d : CleanCap g t => (disks d).2
  have finite (d) := (hY d).extension_integrable cycles (disks d).1 top small
  refine ⟨fun d => capExtension (Y d),finite,?_,?_⟩
  · intro d p r hr rs fit
    exact estimate (hY d) cycles (disks d).1 ht top small hs hr rs (CleanCap.into fit)
  · intro d e
    exact (hY d).same_motion (hY e) d.z.property e.z.property d.nn d.small e.nn e.small
      (disks d).1 (finite e)

end Thomson.DyadicGeo

