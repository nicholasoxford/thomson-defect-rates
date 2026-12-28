module

public import GeoGnomonicMeasure
public import GeoCapLip
public import GeoFaceSign
public import GeoPlaneDet
public import GeoWeightedKernel

@[expose] public section

/-!
# Planar differential estimates for the assembled equilateral development

The coordinate chart can be centered anywhere whose closed chord disk
is contained in the development domain. The positive Jacobian comes
from the orientation of the actual sector labels.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Set DiskMoment Spherical MeasureTheory Metric SourceKernel Filter FineStar
open scoped ENNReal RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

namespace Gnomonic
variable {o : Center} (F : Gnomonic o) {R : ℝ}

theorem sky_interior (hr : 0 < R) {x : Plane} (hx : x ∈ Green.interior R) :
    dist o.val (F.sky x).val ≤ R :=
  (sq_le_sq₀ dist_nonneg hr.le).mp ((F.sky_near x).trans (show DiskMoment.sq x < R^2 from hx).le)

theorem sky_ae (hr : 0 < R) (top : R ≤ 1) {B : Center → Prop}
    (h : ∀ᵐ z ∂RoundCenter.round, B z) :
    ∀ᵐ x ∂volume.restrict (Green.interior R), B (F.sky x) :=
  ae_of_ae_map F.sky_cont.measurable.aemeasurable
    ((Measure.ae_smul_measure h (576:ℝ≥0∞)).filter_mono (ae_mono (F.sky_measure hr top)))

theorem values_deriv {Y : Development} {x : Plane} (hy : DifferentiableAt ℝ Y (F.chart x))
    (v : Plane) : fderiv ℝ (values Y ∘ F.sky) x v =
      vec (fderiv ℝ Y (F.chart x) (fderiv ℝ F.chart x v)) := by
  let L := Complex.equivRealProdCLM.toContinuousLinearMap
  have d := L.hasFDerivAt.comp x (hy.hasFDerivAt.comp x (F.chart_diff x).hasFDerivAt)
  exact congrArg (fun A : Plane →L[ℝ] Plane => A v) d.fderiv

private theorem squared_vec (z : ℂ) : DiskMoment.sq (vec z) = ‖z‖^2 := by
  rw [sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re z)]
  exact add_comm _ _

theorem distortion {Y : Development} {x : Plane} (hx : x ∈ Green.interior R)
    (hy : DifferentiableAt ℝ Y (F.chart x))
    (orient : ∀ v w, 0 < orientedVolume (F.chart x) v w →
      0 < complexArea (fderiv ℝ Y (F.chart x) v) (fderiv ℝ Y (F.chart x) w))
    {d : ℝ} (pos : 0 ≤ d) (bound : ∀ v, ⟪F.chart x,v⟫ = 0 →
      |‖fderiv ℝ Y (F.chart x) v‖^2-‖v‖^2| ≤ d*‖v‖^2) :
    1-2*(d+2*R^2) ≤ Green.area (values Y ∘ F.sky) x ∧ ∀ v,
      DiskMoment.sq (fderiv ℝ (values Y ∘ F.sky) x v) ≤
        (1+2*(d+2*R^2))*DiskMoment.sq v := by
  let A := fderiv ℝ (values Y ∘ F.sky) x
  have metric (v : Plane) : |DiskMoment.sq (A v)-DiskMoment.sq v| ≤
      (d+2*R^2)*DiskMoment.sq v := by
    unfold A
    rw [F.values_deriv hy,squared_vec]
    obtain ⟨lo,hi⟩ := F.chart_metric x v
    have h := bound _ (F.chart_tangent x v)
    have dh := mul_le_mul_of_nonneg_left hi pos
    have nn : 0 ≤ DiskMoment.sq v := (sq_nonneg _).trans hi
    have xx := mul_le_mul_of_nonneg_right (show DiskMoment.sq x < R^2 from hx).le nn
    rw [abs_le] at h ⊢
    constructor <;> linarith only [h,dh,lo,hi,xx,mul_nonneg (sq_nonneg R) nn]
  have nn : 0 ≤ d + 2*R^2 := by positivity
  constructor
  · apply Green.area_of_metric nn A _ metric
    unfold A
    rw [F.values_deriv hy,F.values_deriv hy]
    exact orient _ _ (F.chart_orientation x)
  · intro v
    have nv : 0 ≤ DiskMoment.sq v := (sq_nonneg _).trans (F.chart_metric x v).2
    change DiskMoment.sq (A v) ≤ _
    linarith only [(abs_le.mp (metric v)).2,mul_nonneg nn nv]

def defect {n : ℕ} (g : Ground n) (t R : ℝ) (x : Plane) :=
  2 * (metricError g t (F.sky x) + 2*R^2)

theorem defect_nonneg {n : ℕ} (g : Ground n) (t R : ℝ) (x : Plane) :
    0 ≤ F.defect g t R x := by
  have nn := strain_nonneg g t (F.sky x)
  unfold defect metricError
  positivity

end Gnomonic

variable {n : ℕ} {g : Ground n} {o z : Center} {R s t : ℝ}
    {Y : chordCap z.val s → ℂ} {u : Unmarked g.val t → Fin 6 → Fin n}
    {ψ : Unmarked g.val t → Fin 6 → ℝ} {T : Unmarked g.val t → Unmarked g.val t → SixthMotion}
    (hY : Aligned g.val Subtype.val u T (chordCap z.val s) Y)
    (cycles : ∀ j, Cycle g.val t j.val (u j) (ψ j))
    (cover : ∀ p ∈ chordCap z.val s, ∃ j : Unmarked g.val t, p ∈ starBall g.val j.val)
    (ht : 0 ≤ t) (top : t < 1/100000) (small : spacing n ≤ 1/100) (hs : h n ≤ 1/1000)
    (F : Gnomonic o) (hr : 0 < R) (rs : R ≤ 1)
    (into : ∀ p : Center, dist o.val p.val ≤ R → p.val ∈ chordCap z.val s)

include hY cycles cover top small hr into in
theorem Aligned.gnomonic_lip :
    ∃ K, LipschitzOnWith K (values (capExtension Y) ∘ F.sky) (Green.interior R) := by
  have lip : LipschitzWith 2 F.chart := LipschitzWith.of_dist_le_mul fun x y =>
    F.sky_lipschitz.dist_le_mul x y
  obtain ⟨K,b⟩ := hY.lipschitz_precomp cycles g.property.1.2 top.le small cover
    (Green.convex_interior R) lip.lipschitzOnWith (fun _ h => into _ (F.sky_interior hr h))
  exact ⟨_,Complex.equivRealProdCLM.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith b⟩

include hY cycles cover ht top small hs hr rs into in
theorem Aligned.gnomonic_bounds :
    ∀ᵐ x ∂volume.restrict (Green.interior R),
      1-F.defect g t R x ≤ Green.area (values (capExtension Y) ∘ F.sky) x ∧
      ∀ v, DiskMoment.sq (fderiv ℝ (values (capExtension Y) ∘ F.sky) x v) ≤
        (1+F.defect g t R x)*DiskMoment.sq v := by
  filter_upwards [ae_restrict_mem (Green.measurable_interior R),
    F.sky_ae hr rs (hY.metric_ae cycles cover ht top small hs),
    F.sky_ae hr rs (hY.positive_ae cycles cover top small)] with x hx metric sign
  have mem := into _ (F.sky_interior hr hx)
  obtain ⟨smooth,bound⟩ := metric mem
  exact F.distortion hx ((smooth 1).differentiableAt (by norm_num)) (sign mem)
    (mul_nonneg (by norm_num) (strain_nonneg _ _ _)) bound

end Thomson.DyadicGeo
