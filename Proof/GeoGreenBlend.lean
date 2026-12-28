module

public import GeoGreenPairs
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal

local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

def interior (R : ℝ) := {x : Plane | sq x < R ^ 2}

def blend (t : ℝ) (z : Plane × Plane) := (1-t) • z.1 + t • z.2

def travel (w : (Plane × Plane) × ℝ) := blend w.2 w.1

def pathLaw (R : ℝ) := ((disk R).prod (disk R)).prod (volume.restrict (Ioc (0:ℝ) 1))

theorem measurable_interior (R : ℝ) : MeasurableSet (interior R) :=
  measurableSet_lt cont_sq.measurable measurable_const

theorem disk_le_volume (R : ℝ) : disk R ≤ volume := by
  unfold disk
  refine le_trans (withDensity_mono ?_) withDensity_one.le
  filter_upwards with x
  exact ENNReal.coe_le_one_iff.mpr (show density R x ≤ 1 from weight_le R x)

theorem disk_le (R : ℝ) : disk R ≤ volume.restrict (interior R) := by
  have h : ∀ᵐ x ∂disk R, x ∈ interior R := disk_inside R
  exact (Measure.restrict_eq_self_of_ae_mem h).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) (disk_le_volume R))

theorem continuous_blend (t : ℝ) : Continuous (blend t) :=
  (continuous_fst.const_smul (1-t)).add (continuous_snd.const_smul t)

theorem continuous_travel : Continuous travel :=
  ((continuous_const.sub continuous_snd).smul continuous_fst.fst).add
    (continuous_snd.smul continuous_fst.snd)

theorem sq_sub_le (x y : Plane) : sq (x-y) ≤ 2*(sq x + sq y) := by
  simp only [sq, Prod.fst_sub, Prod.snd_sub]
  linarith only [sq_nonneg (x.1+y.1), sq_nonneg (x.2+y.2)]

theorem blend_mem {R t : ℝ} {x y : Plane}
    (hx : x ∈ interior R) (hy : y ∈ interior R) (ht : t ∈ Icc (0:ℝ) 1) :
    blend t (x,y) ∈ interior R := by
  change sq x < R ^ 2 at hx
  change sq y < R ^ 2 at hy
  change sq _ < _
  have e : sq (blend t (x,y)) = (1-t)*sq x + t*sq y - t*(1-t)*sq (x-y) := by
    simp only [sq, blend, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  rw [e]
  have hn : 0 ≤ sq (x-y) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ht' := sub_nonneg.mpr ht.2
  have h := mul_nonneg (mul_nonneg ht.1 ht') hn
  rcases eq_or_lt_of_le ht.1 with he | hp
  · rw [← he]
    simpa using hx
  linarith only [h, mul_le_mul_of_nonneg_left hx.le ht', mul_lt_mul_of_pos_left hy hp]

theorem affine_le (R : ℝ) {r : ℝ} (hr : 1/2 ≤ r) (b : Plane) {S : Set Plane}
    (hS : MeasurableSet S) :
    disk R ((fun x : Plane => r • x + b) ⁻¹' S) ≤ 4 * volume S := by
  refine (disk_le_volume R _).trans ?_
  have h₁ : Measurable (fun x : Plane => r • x) := continuous_id.const_smul r |>.measurable
  have h₂ : Measurable (fun x : Plane => x + b) := (continuous_add_const _).measurable
  change volume (((fun x : Plane => x + b) ∘ (fun x : Plane => r • x)) ⁻¹' S) ≤ _
  rw [← Measure.map_apply (h₂.comp h₁) hS, ← Measure.map_map h₂ h₁,
    Measure.map_addHaar_smul volume (by linarith : r ≠ 0),
    Measure.map_smul _ h₂.aemeasurable, map_add_right_eq_self,
    Measure.smul_apply, smul_eq_mul]
  have h₂' : Module.finrank ℝ Plane = 2 := by
    change Module.finrank ℝ (ℝ × ℝ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  have h : |(r ^ 2)⁻¹| ≤ 4 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r)), inv_le_iff_one_le_mul₀
      (sq_pos_of_pos (by linarith : 0 < r))]
    nlinarith [sq_nonneg (r-1/2)]
  rw [h₂']
  exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h) _

theorem blend_bound (R t : ℝ) {S : Set Plane} (hS : MeasurableSet S) :
    ((disk R).prod (disk R)) ((blend t) ⁻¹' S) ≤ 4 * disk R univ * volume S := by
  have k : (∫⁻ _ : Plane, (4 : ℝ≥0∞) * volume S ∂disk R) =
      4 * disk R univ * volume S := by
    rw [lintegral_const, mul_right_comm]
  rw [← k]
  rcases le_total (1/2) t with h | h
  · rw [Measure.prod_apply ((continuous_blend t).measurable hS)]
    apply lintegral_mono
    intro x
    have e : Prod.mk x ⁻¹' (blend t ⁻¹' S) = (fun y : Plane => t • y + (1-t) • x) ⁻¹' S := by
      ext y
      simp only [mem_preimage, blend, add_comm (t • y)]
    change disk R (Prod.mk x ⁻¹' (blend t ⁻¹' S)) ≤ _
    rw [e]
    exact affine_le R h _ hS
  · rw [Measure.prod_apply_symm ((continuous_blend t).measurable hS)]
    exact lintegral_mono (fun y => affine_le R (by linarith : 1/2 ≤ 1-t) (t • y) hS)

theorem ends_inside (R : ℝ) :
    ∀ᵐ z ∂(disk R).prod (disk R), z.1 ∈ interior R ∧ z.2 ∈ interior R := by
  rw [Measure.ae_prod_iff_ae_ae (p := fun z : Plane × Plane => z.1 ∈ interior R ∧ z.2 ∈ interior R) ((measurable_interior R).prod (measurable_interior R))]
  filter_upwards [disk_inside R] with x hx
  filter_upwards [disk_inside R] with y hy
  exact ⟨hx,hy⟩

theorem travel_bound (R : ℝ) :
    (pathLaw R).map travel ≤ (4 * disk R univ) • volume.restrict (interior R) := by
  have h : (pathLaw R).map travel ≤ (4 * disk R univ) • volume := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply continuous_travel.measurable hS, pathLaw,
      Measure.prod_apply_symm (continuous_travel.measurable hS), Measure.smul_apply, smul_eq_mul]
    refine (lintegral_mono (fun t => blend_bound R t hS)).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    simp
  have a : ∀ᵐ x ∂(pathLaw R).map travel, x ∈ interior R := by
    rw [ae_map_iff (p := fun x => x ∈ interior R) continuous_travel.measurable.aemeasurable (measurable_interior R)]
    apply (Measure.ae_prod_iff_ae_ae (p := fun z => travel z ∈ interior R) (continuous_travel.measurable (measurable_interior R))).mpr
    filter_upwards [ends_inside R] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact blend_mem hz.1 hz.2 ⟨ht.1.le, ht.2⟩
  rw [← Measure.restrict_smul]
  exact (Measure.restrict_eq_self_of_ae_mem a).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) h)

variable {R : ℝ} {δ : Plane → ℝ}

theorem travel_ae {p : Plane → Prop} (h : ∀ᵐ x ∂volume.restrict (interior R), p x) :
    ∀ᵐ w ∂pathLaw R, p (travel w) :=
  ae_of_ae_map continuous_travel.measurable.aemeasurable
    ((Measure.ae_smul_measure h (4 * disk R univ)).filter_mono (ae_mono (travel_bound R)))

theorem travel_cost (hi : IntegrableOn δ (interior R))
    (hn : 0 ≤ᵐ[volume.restrict (interior R)] δ) :
    Integrable (fun w => δ (travel w)) (pathLaw R) ∧
    (∫ w, δ (travel w) ∂pathLaw R) ≤
      4 * (disk R).real univ * ∫ x in interior R, δ x := by
  have i : Integrable δ ((4 * disk R univ) • volume.restrict (interior R)) :=
    hi.integrable.smul_measure (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
  have i' := i.mono_measure (travel_bound R)
  refine ⟨i'.comp_measurable continuous_travel.measurable, ?_⟩
  rw [← integral_map continuous_travel.measurable.aemeasurable i'.aestronglyMeasurable]
  refine (integral_mono_measure (travel_bound R) (Measure.ae_smul_measure hn _) i).trans ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul]
  norm_num [Measure.real]

end Thomson.DyadicGeo.DiskMoment.Green

