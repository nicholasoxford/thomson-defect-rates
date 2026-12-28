module

public import GeoGnomonicDistortion

@[expose] public section

/-!
# All inputs for weighted Green comparison from a covered clean cap

A single gnomonic disk can be centered anywhere with the indicated
clearance inside the cap. The integrated differential error uses exactly
the local strain of the original configuration.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Set DiskMoment Spherical MeasureTheory Metric SourceKernel Filter FineStar
open scoped ENNReal RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {n : ℕ} {g : Ground n} {o z : Center} {R s t : ℝ}

theorem strain_integrable (g : Ground n) (ht : 0 ≤ t) :
    Integrable (strain g t) RoundCenter.round := by
  have m := Real.continuous_sqrt.comp_aestronglyMeasurable
    (local_int g t (h n)).aestronglyMeasurable
  refine (integrable_const (t + (h n)^2)).mono' (m.add aestronglyMeasurable_const) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (strain_nonneg _ _ _)]
  exact strain_sup g ht p

namespace Gnomonic
variable (F : Gnomonic o)

theorem sky_restrict (hr : 0 < R) (top : R ≤ 1) :
    (volume.restrict (Green.interior R)).map F.sky ≤
      (576:ℝ≥0∞) • RoundCenter.round.restrict (closedBall o R) := by
  have support : ∀ᵐ p ∂(volume.restrict (Green.interior R)).map F.sky,
      p ∈ closedBall o R := by
    apply (ae_map_iff F.sky_cont.measurable.aemeasurable measurableSet_closedBall).mpr
    filter_upwards [ae_restrict_mem (Green.measurable_interior _)] with x hx
    rw [dist_comm]
    exact F.sky_interior hr hx
  rw [← Measure.restrict_smul]
  exact (Measure.restrict_eq_self_of_ae_mem support).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) (F.sky_measure hr top))

theorem strain_pullback (hr : 0 < R) (top : R ≤ 1) (ht : 0 ≤ t) (g : Ground n) :
    IntegrableOn (fun x => strain g t (F.sky x)) (Green.interior R) ∧
    (∫ x in Green.interior R, strain g t (F.sky x)) ≤
      576 * ∫ p in closedBall o R, strain g t p ∂RoundCenter.round := by
  have i : Integrable (strain g t) ((576:ℝ≥0∞) • RoundCenter.round.restrict (closedBall o R)) :=
    (strain_integrable g ht).integrableOn.integrable.smul_measure (by norm_num)
  have j := i.mono_measure (F.sky_restrict hr top)
  refine ⟨j.comp_measurable F.sky_cont.measurable,?_⟩
  rw [← integral_map F.sky_cont.measurable.aemeasurable j.aestronglyMeasurable]
  refine (integral_mono_measure (F.sky_restrict hr top)
    (ae_of_all _ (strain_nonneg g t)) i).trans ?_
  rw [integral_smul_measure,smul_eq_mul]
  norm_num

theorem defect_integral (hr : 0 < R) (top : R ≤ 1) (ht : 0 ≤ t) (g : Ground n) :
    IntegrableOn (F.defect g t R) (Green.interior R) ∧
    (∫ x in Green.interior R, F.defect g t R x) ≤
      18000000 * ((∫ p in closedBall o R, strain g t p ∂RoundCenter.round) + R^4) := by
  let := Green.interior_finite hr
  obtain ⟨i,b⟩ := F.strain_pullback hr top ht g
  have si := i.integrable.const_mul (15000:ℝ)
  have m := mul_le_mul_of_nonneg_right (Green.interior_mass hr) (sq_nonneg R)
  have nn : 0 ≤ ∫ p in closedBall o R, strain g t p ∂RoundCenter.round :=
    integral_nonneg (strain_nonneg g t)
  refine ⟨(si.add (integrable_const (2*R^2))).const_mul 2,?_⟩
  unfold defect metricError
  rw [integral_const_mul,integral_add si (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul]
  linarith only [m,b,nn,show 0 ≤ R^4 by positivity]

end Gnomonic

variable {Y : chordCap z.val s → ℂ} {u : Unmarked g.val t → Fin 6 → Fin n}
    {ψ : Unmarked g.val t → Fin 6 → ℝ} {T : Unmarked g.val t → Unmarked g.val t → SixthMotion}
    (hY : Aligned g.val Subtype.val u T (chordCap z.val s) Y)
    (cycles : ∀ j, Cycle g.val t j.val (u j) (ψ j))
    (cover : ∀ p ∈ chordCap z.val s, ∃ j : Unmarked g.val t, p ∈ starBall g.val j.val)
    (ht : 0 ≤ t) (top : t < 1/100000) (small : spacing n ≤ 1/100) (hs : h n ≤ 1/1000)
    (F : Gnomonic o) (hr : 0 < R) (rs : R ≤ 1)
    (into : ∀ p : Center, dist o.val p.val ≤ R → p.val ∈ chordCap z.val s)

include hY cycles cover top small in
theorem Aligned.extension_integrable :
    Integrable (fun q : Center => capExtension Y q.val) RoundCenter.round := by
  let : CompactSpace Center := compact_sphere
  let S := {q : Center | q.val ∈ chordCap z.val s}
  have sc : IsClosed S := (chordCap_compact z.val s).isClosed.preimage continuous_subtype_val
  have cont : ContinuousOn (capExtension Y) (chordCap z.val s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : (chordCap z.val s).domRestrict (capExtension Y) = Y := by
      funext a
      exact capExtension_value Y a a.property.1
    rw [eq]
    exact hY.continuous cycles g.property.1.2 top.le small cover
  let f := fun q : Center => capExtension Y q.val
  have c : ContinuousOn f S :=
    cont.comp continuous_subtype_val.continuousOn (fun _ h => h)
  have eq : S.indicator f = f := by
    funext p
    by_cases hp : p ∈ S
    · exact indicator_of_mem hp _
    rw [indicator_of_notMem hp]
    have no : normalizeRay p.val ∉ chordCap z.val s := by rw [normalizeRay_self p.property]; exact hp
    unfold f
    rw [capExtension,dite_eq_right no]
  change Integrable f RoundCenter.round
  rw [← eq]
  exact (integrable_indicator_iff sc.measurableSet).mpr
    (c.integrableOn_compact sc.isCompact)

include hY cycles cover ht top small hs hr rs into in
theorem Aligned.gnomonic_data :
    ∃ K, Integrable (fun q : Center => capExtension Y q.val) RoundCenter.round ∧
    LipschitzOnWith K (values (capExtension Y) ∘ F.sky) (Green.interior R) ∧
    IntegrableOn (F.defect g t R) (Green.interior R) ∧
    0 ≤ᵐ[volume.restrict (Green.interior R)] F.defect g t R ∧
    (∀ᵐ x ∂volume.restrict (Green.interior R),
      1-F.defect g t R x ≤ Green.area (values (capExtension Y) ∘ F.sky) x) ∧
    (∀ᵐ x ∂volume.restrict (Green.interior R), ∀ v,
      DiskMoment.sq (fderiv ℝ (values (capExtension Y) ∘ F.sky) x v) ≤
        (1+F.defect g t R x)*DiskMoment.sq v) ∧
    (∫ x in Green.interior R, F.defect g t R x) ≤
      18000000 * ((∫ p in closedBall o R, strain g t p ∂RoundCenter.round) + R^4) := by
  obtain ⟨K,lip⟩ := hY.gnomonic_lip cycles cover top small F hr into
  have bounds := hY.gnomonic_bounds cycles cover ht top small hs F hr rs into
  obtain ⟨hi,b⟩ := F.defect_integral hr rs ht g
  exact ⟨K,hY.extension_integrable cycles cover top small,lip,hi,ae_of_all _ (F.defect_nonneg g t R),
    bounds.mono fun _ h => h.1,bounds.mono fun _ h => h.2,b⟩

end Thomson.DyadicGeo
