module

public import GeoFaceAE
public import GeoStarAnchored

@[expose] public section

/-!
# Differential distortion of a single assembled development

An ambient extension by positive radial normalization agrees locally
with a fixed motion of a sector wherever the ray lies off the finite
set of wall planes and the cap boundary. Those exceptional sets have
zero round area. The derivative below is the Fréchet derivative of the
assembled extension itself.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Filter Topology Spherical FineStar FineStar.Cycle RadialStars
open scoped Classical
attribute [local instance] Spherical.sphMeas Spherical.sphBor

def capExtension {K : Set Point} (Y : K → ℂ) (p : Point) : ℂ :=
  if h : normalizeRay p ∈ K then Y ⟨normalizeRay p,h⟩ else 0

theorem capExtension_value {K : Set Point} (Y : K → ℂ) (p : K) (hp : ‖p.val‖ = 1) :
    capExtension Y p.val = Y p := by
  have eq := normalizeRay_self hp
  have h : normalizeRay p.val ∈ K := eq.symm ▸ p.property
  rw [capExtension,dite_eq_left h]
  exact congrArg Y (Subtype.ext eq)

variable {n : ℕ} {I : Type*} {x : Config n}
    {v : I → Fin n} {y : I → Fin 6 → Fin n} {D : I → I → SixthMotion}
    {o : Center} {R : ℝ} {Y : chordCap o.val R → ℂ}

theorem Aligned.local_extension (h : Aligned x v y D (chordCap o.val R) Y)
    {z : Center} (inside : dist o.val z.val < R) {i : I}
    (near : z.val ∈ starBall x (v i)) :
    ∃ M : SixthMotion, capExtension Y =ᶠ[𝓝 z.val]
      (fun q => M.act (chart x (v i) (y i) (normalizeRay q))) := by
  obtain ⟨A,loc,_,agree⟩ := h
  let p : chordCap o.val R := ⟨z.val,z.property,inside.le⟩
  obtain ⟨d,dp,keep⟩ := Metric.eventually_nhds_iff.mp (loc p i near)
  have nz : 0 < ‖z.val‖ := by rw [z.property]; exact zero_lt_one
  have cn : ContinuousAt normalizeRay z.val :=
    (continuous_norm.continuousAt.inv₀ nz.ne').smul continuousAt_id
  have tn : Tendsto normalizeRay (𝓝 z.val) (𝓝 z.val) :=
    by simpa only [normalizeRay_self z.property] using cn.tendsto
  refine ⟨A p i,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds nz),
    tn.eventually (Metric.ball_mem_nhds z.val dp),
    tn.eventually (Metric.isOpen_ball.mem_nhds (show z.val ∈ Metric.ball o.val R by
        rwa [Metric.mem_ball,dist_comm])),
    tn.eventually (Metric.isOpen_ball.mem_nhds
      (show z.val ∈ Metric.ball (x (v i)) (7/10*spacing n) by
        rw [Metric.mem_ball,dist_comm]; exact near.2))]
    with q hq hq' hc hi
  have one := normalizeRay_unit hq
  have member : normalizeRay q ∈ chordCap o.val R :=
    ⟨one,(dist_comm _ _).trans_le (Metric.mem_ball.mp hc).le⟩
  have active : normalizeRay q ∈ starBall x (v i) :=
    ⟨one,(dist_comm _ _).trans_lt (Metric.mem_ball.mp hi)⟩
  rw [capExtension,dite_eq_left member,agree ⟨normalizeRay q,member⟩ i active,
    keep (y := ⟨normalizeRay q,member⟩) (Metric.mem_ball.mp hq')]

variable {g : Ground n} {t : ℝ}
    {u : Unmarked g.val t → Fin 6 → Fin n} {φ : Unmarked g.val t → Fin 6 → ℝ}
    {T : Unmarked g.val t → Unmarked g.val t → SixthMotion}

theorem Aligned.metric_ae
    (h : Aligned g.val Subtype.val u T (chordCap o.val R) Y)
    (cycles : ∀ i, Cycle g.val t i.val (u i) (φ i))
    (cover : ∀ p ∈ chordCap o.val R, ∃ i : Unmarked g.val t, p ∈ starBall g.val i.val)
    (ht : 0 ≤ t) (top : t < 1/100000) (small : spacing n ≤ 1/100) (hs : Thomson.h n ≤ 1/1000) :
    ∀ᵐ z : Center ∂RoundCenter.round, z.val ∈ chordCap o.val R →
      (∀ m : ℕ, ContDiffAt ℝ m (capExtension Y) z.val) ∧
      ∀ v : Point, inner ℝ z.val v = 0 →
        |‖fderiv ℝ (capExtension Y) z.val v‖^2-‖v‖^2| ≤ metricError g t z * ‖v‖^2 := by
  have unit := g.property.1.2
  have tol : t ≤ 1/1000 := by linarith
  have off : ∀ᵐ z : Center ∂RoundCenter.round, ∀ i a l,
      rayCoords ((cycles i).triple_independent unit tol a) l z.val ≠ 0 :=
    ae_all_iff.mpr fun i => sector_walls_null (cycles i) unit tol
  filter_upwards [off,height_ae_ne o (1-R^2/2)] with z walls boundary
  intro mem
  have inside : dist o.val z.val < R := by
    apply mem.2.lt_of_ne
    intro e
    apply boundary
    have f := CapLip.dist_sq o z
    rw [e] at f
    unfold height
    linarith only [f]
  obtain ⟨i,near⟩ := cover z.val mem
  obtain ⟨M,map⟩ := h.local_extension inside (i := i) near
  obtain ⟨a,r,hr⟩ := (cycles i).ball_cover unit top.le small z.property near.2.le
  have sec := sector_neighborhood (cycles i) unit tol z.property r hr (walls i a)
  let F := sectorMap (cycles i) unit tol a
  have eq : capExtension Y =ᶠ[𝓝 z.val] (fun q => M.act (F q)) := by
    filter_upwards [map,sec] with q hq he
    exact hq.trans (congrArg M.act he)
  constructor
  · intro m
    have smooth : ContDiffAt ℝ m F z.val := (sector_at_ray (cycles i) unit tol r).2 m
    have motion : ContDiffAt ℝ m (fun q => M.act (F q)) z.val :=
      (contDiffAt_const.mul smooth).add contDiffAt_const
    exact motion.congr_of_eventuallyEq eq
  · intro v tan
    rw [eq.fderiv_eq]
    exact sector_metric (cycles i) ht top i.property small hs near r M v tan

end Thomson.DyadicGeo
