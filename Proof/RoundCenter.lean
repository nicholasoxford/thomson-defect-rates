module

public import Holonomy
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Uniform heights on the unit sphere in three dimensions -/

noncomputable section
namespace Thomson

open Real MeasureTheory Metric Set WithLp
open scoped RealInnerProductSpace ENNReal

local instance roundCenterMeas : MeasurableSpace Center := borel Center
local instance roundCenterBorel : BorelSpace Center := ⟨rfl⟩

namespace RoundCenter

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Vertical := WithLp 2 (ℝ × Plane)

/-- The filled cone in the unit ball seen above normalized height t. -/
def cone (p : Point) (t : ℝ) : Set Point :=
  {x | ‖x‖ ≤ 1 ∧ t * ‖x‖ ≤ inner ℝ p x}

theorem cone_measurable (p : Point) (t : ℝ) : MeasurableSet (cone p t) :=
  (isClosed_le continuous_norm continuous_const).measurableSet.inter
    (isClosed_le (continuous_const.mul continuous_norm)
      (continuous_const.inner continuous_id)).measurableSet

private def axis : Vertical := toLp 2 (1, 0)

private theorem vertical_axis {p : Point} (hp : ‖p‖ = 1) :
    ∃ e : Vertical ≃ₗᵢ[ℝ] Point, e axis = p := by
  have dim : Module.finrank ℝ Vertical = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq, Module.finrank_prod,
      Module.finrank_self, finrank_euclideanSpace_fin]
  let e : Vertical ≃ₗᵢ[ℝ] Point :=
    ((stdOrthonormalBasis ℝ Vertical).reindex (finCongr dim)).repr
  have ha : ‖e axis‖ = ‖p‖ := by
    rw [e.norm_map, hp, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1),
      WithLp.prod_norm_sq_eq_of_L2]
    simp [axis]
  exact ⟨e.trans (Submodule.span ℝ {e axis - p})ᗮ.reflection, Submodule.reflection_sub ha⟩

private def region (t : ℝ) : Set (ℝ × Plane) :=
  {y | 0 ≤ y.1 ∧ y.1^2 + ‖y.2‖^2 ≤ 1 ∧ t^2 * (y.1^2 + ‖y.2‖^2) ≤ y.1^2}

private theorem pullback {p : Point} {t : ℝ} (ht : 0 ≤ t)
    (e : Vertical ≃ₗᵢ[ℝ] Point) (he : e axis = p) :
    (e ∘ toLp 2) ⁻¹' cone p t = region t := by
  ext ⟨z, u⟩
  have coord : inner ℝ p (e (toLp 2 (z, u))) = z := by
    rw [← he, e.inner_map_map, WithLp.prod_inner_apply]
    simp [axis]
  have norm : ‖e (toLp 2 (z, u))‖ ^ 2 = z^2 + ‖u‖^2 := by
    rw [e.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  change ‖e (toLp 2 (z, u))‖ ≤ 1 ∧ t * ‖e (toLp 2 (z, u))‖ ≤
    inner ℝ p (e (toLp 2 (z, u))) ↔ 0 ≤ z ∧ z^2 + ‖u‖^2 ≤ 1 ∧
      t^2 * (z^2 + ‖u‖^2) ≤ z^2
  rw [coord, ← norm, ← sq_le_sq₀ (norm_nonneg _) (zero_le_one' ℝ), one_pow, ← mul_pow]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨le_trans (by positivity) b, a, pow_le_pow_left₀ (by positivity) b 2⟩
  · rintro ⟨hz,a,b⟩
    exact ⟨a, (sq_le_sq₀ (by positivity) hz).mp b⟩

private theorem disc {r : ℝ} (hr : 0 ≤ r) :
    volume.real {u : Plane | ‖u‖^2 ≤ r} = r * π := by
  have id : {u : Plane | ‖u‖^2 ≤ r} = closedBall 0 (√r) := by
    ext u
    simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg u) hr]
  rw [id, measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (sqrt_nonneg _), ENNReal.toReal_ofReal pi_pos.le,
    Real.sq_sqrt hr]

private def innerArea (t z : ℝ) := z^2 * ((1 / t^2 - 1) * π)
private def outerArea (z : ℝ) := (1 - z^2) * π

private theorem slices {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (z : ℝ) :
    volume.real (Prod.mk z ⁻¹' region t) =
      (Ico 0 t).indicator (innerArea t) z + (Icc t 1).indicator outerArea z := by
  by_cases h : z ∈ Ico 0 t
  · have low := h.1
    have lt := h.2
    have pos := lt_of_le_of_lt low lt
    have small : t^2 ≤ 1 := by nlinarith
    have bound : z^2 / t^2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (pow_le_pow_left₀ low lt.le _)
    have nonneg : 0 ≤ z^2 / t^2 - z^2 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg _) small
    have eq : Prod.mk z ⁻¹' region t = {u : Plane | ‖u‖^2 ≤ z^2 / t^2 - z^2} := by
      ext u
      change (0 ≤ z ∧ z^2 + ‖u‖^2 ≤ 1 ∧ t^2 * (z^2 + ‖u‖^2) ≤ z^2) ↔ _
      rw [mem_ofPred_eq, le_sub_iff_add_le, add_comm (‖u‖^2),
        le_div_iff₀ (by positivity), mul_comm _ (t^2)]
      exact ⟨fun x => x.2.2, fun H => ⟨low,
        le_trans (by rw [le_div_iff₀ (by positivity), mul_comm]; exact H) bound, H⟩⟩
    rw [eq, disc nonneg, indicator_of_mem h, indicator_of_notMem
      (show z ∉ Icc t 1 from fun hz => lt.not_ge hz.1), add_zero]
    unfold innerArea
    ring
  rw [indicator_of_notMem h, zero_add]
  by_cases h' : z ∈ Icc t 1
  · have low := ht.trans h'.1
    have high := h'.2
    have pos : 0 ≤ 1 - z^2 := by nlinarith
    have eq : Prod.mk z ⁻¹' region t = {u : Plane | ‖u‖^2 ≤ 1 - z^2} := by
      ext u
      change (0 ≤ z ∧ z^2 + ‖u‖^2 ≤ 1 ∧ t^2 * (z^2 + ‖u‖^2) ≤ z^2) ↔ _
      rw [mem_ofPred_eq, le_sub_iff_add_le, add_comm (‖u‖^2)]
      exact ⟨fun x => x.2.1, fun H => ⟨low, H,
        (mul_le_of_le_one_right (sq_nonneg t) H).trans (pow_le_pow_left₀ ht h'.1 _)⟩⟩
    rw [eq, disc pos, indicator_of_mem h']
    rfl
  have empty : Prod.mk z ⁻¹' region t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨low, norm, _⟩ := (hu : 0 ≤ z ∧ z^2 + ‖u‖^2 ≤ 1 ∧ _)
    exact h' ⟨le_of_not_gt (fun lt => h ⟨low, lt⟩), by nlinarith [sq_nonneg ‖u‖]⟩
  rw [empty, measureReal_empty, indicator_of_notMem h']

private theorem slice_integral {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∫ z, volume.real (Prod.mk z ⁻¹' region t)) = (1 - t) * (2 * π / 3) := by
  have ci : Continuous (innerArea t) := by unfold innerArea; fun_prop
  have co : Continuous outerArea := by unfold outerArea; fun_prop
  have ii : Integrable ((Ico 0 t).indicator (innerArea t)) :=
    (ci.integrableOn_Icc.mono_set Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have io : Integrable ((Icc t 1).indicator outerArea) :=
    co.integrableOn_Icc.integrable_indicator measurableSet_Icc
  simp_rw [slices ht ht']
  rw [integral_add ii io, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Icc, integral_Ico_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_of_le ht']
  unfold innerArea outerArea
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (by exact continuous_const.intervalIntegrable _ _)
      (by exact (continuous_id.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow, integral_pow, smul_eq_mul]
  by_cases h : t = 0
  · subst t
    norm_num
    ring
  · field_simp
    ring

/-- Cavalieri's principle applied to the cone slices. -/
theorem cone_volume {p : Point} (hp : ‖p‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    volume.real (cone p t) = (1-t) * (2 * π / 3) := by
  obtain ⟨e, he⟩ := vertical_axis hp
  have mp := e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Plane)
  have m := cone_measurable p t
  have eq := mp.measure_preimage m.nullMeasurableSet
  rw [pullback ht e he] at eq
  have measurable := mp.measurable m
  rw [pullback ht e he] at measurable
  have fin (z : ℝ) : volume (Prod.mk z ⁻¹' region t) < ∞ := by
    apply measure_lt_top_mono (t := closedBall 0 (1 : ℝ)) _ measure_closedBall_lt_top
    intro u hu
    have h : z^2 + ‖u‖^2 ≤ 1 := hu.2.1
    rw [mem_closedBall, dist_zero_right]
    nlinarith [sq_nonneg z]
  rw [measureReal_def, ← eq, Measure.volume_eq_prod, Measure.prod_apply measurable,
    ← integral_toReal (measurable_measure_prodMk_left measurable).aemeasurable
      (Filter.Eventually.of_forall fin)]
  exact slice_integral ht ht'

private def north : Point := EuclideanSpace.single 0 (1 : ℝ)

private theorem north_norm : ‖north‖ = 1 := by
  simp [north, EuclideanSpace.single]

open Classical in
private def unitVector (x : Point) : Point :=
  if x = 0 then north else ‖x‖⁻¹ • x

private theorem unit_norm (x : Point) : ‖unitVector x‖ = 1 := by
  by_cases h : x = 0
  · simpa [unitVector, h] using north_norm
  · rw [unitVector, ite_eq_right h, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr h)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The arbitrary image of the origin has no effect on the pushforward. -/
def direction (x : Point) : Center := ⟨unitVector x, unit_norm x⟩

theorem direction_measurable : Measurable direction := by
  have m : Measurable unitVector := by
    unfold unitVector
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_id.norm.inv.smul measurable_id)
  have eq : roundCenterMeas = MeasurableSpace.comap (Subtype.val : Center → Point)
      (inferInstance : MeasurableSpace Point) := by
    rw [BorelSpace.measurable_eq (α := Point)]
    exact borel_comap
  rw [eq]
  exact m.subtype_mk

/-- Push forward uniform volume on the unit ball by radial projection. -/
def round : Measure Center :=
  (ENNReal.ofReal (3 / (4*π))) •
    (volume.restrict (closedBall (0 : Point) 1)).map direction

instance round_probability : IsProbabilityMeasure round := by
  constructor
  rw [round, Measure.smul_apply, Measure.map_apply direction_measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 / (4 * π))]
  rw [show 3 / (4*π) * (π*4/3) = 1 by field_simp, ENNReal.ofReal_one]

def closedCap (p : Point) (t : ℝ) : Set Center := {z | t ≤ inner ℝ p z.val}
def openCap (p : Point) (t : ℝ) : Set Center := {z | t < inner ℝ p z.val}

theorem closedCap_measurable (p : Point) (t : ℝ) : MeasurableSet (closedCap p t) :=
  (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet

theorem openCap_measurable (p : Point) (t : ℝ) : MeasurableSet (openCap p t) :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet

private theorem cap_preimage (p : Point) (t : ℝ) :
    volume (direction ⁻¹' closedCap p t ∩ closedBall 0 1) = volume (cone p t) := by
  have ae : ∀ᵐ x : Point ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  apply measure_congr
  filter_upwards [ae] with x hx
  apply propext
  change (t ≤ inner ℝ p (unitVector x) ∧ x ∈ closedBall 0 (1 : ℝ)) ↔ _
  rw [unitVector, ite_eq_right hx, real_inner_smul_right,
    le_inv_mul_iff₀ (norm_pos_iff.mpr hx), mul_comm ‖x‖,
    mem_closedBall, dist_zero_right, and_comm]
  rfl

theorem positive_cap {p : Point} (hp : ‖p‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    round.real (closedCap p t) = (1-t)/2 := by
  rw [measureReal_def, round, Measure.smul_apply,
    Measure.map_apply direction_measurable (closedCap_measurable _ _),
    Measure.restrict_apply (direction_measurable (closedCap_measurable _ _)),
    cap_preimage, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 / (4 * π)),
    ← measureReal_def, cone_volume hp ht ht']
  field_simp
  ring

/-- Passing from the closed cap to the open cap costs no mass.
The proof squeezes between neighboring closed caps. -/
theorem positive_open {p : Point} (hp : ‖p‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    round.real (openCap p t) = (1-t)/2 := by
  refine le_antisymm ?_ ?_
  · rw [← positive_cap hp ht ht']
    have sub : openCap p t ⊆ closedCap p t := fun z hx =>
      (show t < inner ℝ p z.val from hx).le
    exact measureReal_mono sub
  · apply le_of_forall_pos_le_add
    intro ε hε
    by_cases h : t + ε ≤ 1
    · have sub : closedCap p (t+ε) ⊆ openCap p t := fun _ hx =>
        lt_of_lt_of_le (lt_add_of_pos_right _ hε) hx
      have mass := measureReal_mono (μ := round) sub
      rw [positive_cap hp (by linarith : 0 ≤ t+ε) h] at mass
      linarith
    · linarith [measureReal_nonneg (μ := round) (s := openCap p t)]

theorem closed_mass {p : Point} (hp : ‖p‖ = 1) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) :
    round.real (closedCap p t) = (1-t)/2 := by
  rcases le_total 0 t with h | h
  · exact positive_cap hp h ht'
  have eq : closedCap p t = (openCap (-p) (-t))ᶜ := by
    ext z
    simp [closedCap, openCap, inner_neg_left]
  rw [eq, probReal_compl_eq_one_sub (openCap_measurable _ _),
    positive_open (p := -p) (by simpa using hp) (by linarith) (by linarith)]
  ring

theorem open_mass {p : Point} (hp : ‖p‖ = 1) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) :
    round.real (openCap p t) = (1-t)/2 := by
  have eq : openCap p t = (closedCap (-p) (-t))ᶜ := by
    ext z
    simp [closedCap, openCap, inner_neg_left]
  rw [eq, probReal_compl_eq_one_sub (closedCap_measurable _ _),
    closed_mass (p := -p) (by simpa using hp) (by linarith) (by linarith)]
  ring

/-- Every unit direction has the uniform height law on [-1, 1]. -/
theorem law : RoundLaw round := by
  intro p hp a b ha hab hb
  have eq : zone p a b = closedCap p a \ openCap p b := by
    ext z
    simp [zone, closedCap, openCap]
  have sub : openCap p b ⊆ closedCap p a := fun _ hz => hab.trans (le_of_lt hz)
  rw [eq, measureReal_sdiff sub (openCap_measurable _ _),
    closed_mass hp ha (hab.trans hb), open_mass hp (ha.trans hab) hb]
  ring

/-- The action on centers of any orthogonal transformation of the ambient space. -/
def act (e : Point ≃ₗᵢ[ℝ] Point) (z : Center) : Center :=
  ⟨e z.val, by rw [e.norm_map, z.property]⟩

theorem direction_act (e : Point ≃ₗᵢ[ℝ] Point) {x : Point} (hx : x ≠ 0) :
    act e (direction x) = direction (e x) := by
  apply Subtype.ext
  change e (unitVector x) = unitVector (e x)
  rw [unitVector, unitVector, ite_eq_right hx,
    ite_eq_right (show e x ≠ 0 from (map_ne_zero_iff e e.injective).mpr hx), e.norm_map, map_smul]

/-- The constructed probability measure is invariant under all orthogonal
transformations, including reflections. -/
theorem invariant (e : Point ≃ₗᵢ[ℝ] Point) : MeasurePreserving (act e) round round := by
  have continuous : Continuous (act e) :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨continuous.measurable, ?_⟩
  ext s hs
  have m := continuous.measurable hs
  have pre := (direction_measurable hs).inter (measurableSet_closedBall
    (x := (0 : Point)) (ε := (1 : ℝ)))
  rw [Measure.map_apply continuous.measurable hs, round,
    Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply direction_measurable m,
    Measure.map_apply direction_measurable hs,
    Measure.restrict_apply (direction_measurable m),
    Measure.restrict_apply (direction_measurable hs),
    ← e.measurePreserving.measure_preimage pre.nullMeasurableSet]
  congr 1
  apply measure_congr
  have ae : ∀ᵐ x : Point ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae] with x hx
  apply propext
  simp only [mem_inter_iff, mem_preimage, mem_closedBall, dist_zero_right,
    direction_act e hx, e.norm_map]

theorem belt_mass {p : Point} (hp : ‖p‖ = 1) {α w : ℝ}
    (hw : 0 ≤ w) (le : w ≤ α) (hs : α ≤ 1/10) :
    round.real (belt α w p) = sin α * sin w :=
  belt_area law hp hw le hs

end RoundCenter

/-- An unconditional probability law of test-circle centers. -/
theorem roundLaw_exists : ∃ μ : Measure Center, IsProbabilityMeasure μ ∧ RoundLaw μ :=
  ⟨RoundCenter.round, RoundCenter.round_probability, RoundCenter.law⟩

end Thomson
