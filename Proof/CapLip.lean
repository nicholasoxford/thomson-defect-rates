module

public import RoundCenter

@[expose] public section

/-! # Signed cap averages on the unit sphere

We use the Borel probability law constructed in RoundCenter. The averaging
operator is deliberately unnormalized, as on p. 6 of the tolerance note.
-/

noncomputable section
namespace Thomson
open Real MeasureTheory Set RoundCenter
open scoped ENNReal

local instance capCenterMeas : MeasurableSpace Center := borel Center
local instance capCenterBorel : BorelSpace Center := ⟨rfl⟩

namespace CapLip

/-- A closed spherical cap with axis x. -/
def cap (α : ℝ) (x : Center) := closedCap x.val (cos α)

theorem cap_measurable (α : ℝ) (x : Center) : MeasurableSet (cap α x) :=
  closedCap_measurable _ _

theorem cap_mass (α : ℝ) (x : Center) :
    round.real (cap α x) = (1 - cos α)/2 :=
  closed_mass x.property (neg_one_le_cos _) (cos_le_one _)

def average (α : ℝ) (b : Center → ℝ) (x : Center) : ℝ :=
  ∫ z in cap α x, b z ∂round

def radius (α : ℝ) := √(2 - 2 * cos α)

theorem radius_sq (α : ℝ) : (radius α)^2 = 2 - 2 * cos α :=
  Real.sq_sqrt (by linarith [cos_le_one α])

theorem radius_le {α : ℝ} (ha : 0 ≤ α) : radius α ≤ α := by
  apply (sq_le_sq₀ (show 0 ≤ radius α from Real.sqrt_nonneg _) ha).mp
  rw [radius_sq]
  have id := cos_two_mul_eq_one_sub (α / 2)
  rw [show 2 * (α / 2) = α by ring] at id
  linarith [sin_sq_le_sq (x := α / 2)]

theorem dist_sq (x z : Center) :
    dist x.val z.val ^ 2 = 2 - 2 * inner ℝ x.val z.val := by
  rw [dist_eq_norm, norm_sub_sq_real, x.property, z.property]
  ring

theorem mem_cap_iff (α : ℝ) (x z : Center) :
    z ∈ cap α x ↔ dist x.val z.val ≤ radius α := by
  change cos α ≤ inner ℝ x.val z.val ↔ _
  have hr : 0 ≤ radius α := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ dist_nonneg hr, dist_sq, radius_sq]
  constructor <;> intro h <;> linarith

/-- A point removed from one cap is within chord distance d of its rim.
Its excess height is at most radius times d, even for large displacements. -/
theorem height_bound {α : ℝ} {x y z : Center} (inside : z ∈ cap α x)
    (outside : z ∉ cap α y) :
    inner ℝ x.val z.val ≤ cos α + radius α * dist x.val y.val := by
  have rx := (mem_cap_iff _ _ _).mp inside
  have ry := lt_of_not_ge (mt (mem_cap_iff _ _ _).mpr outside)
  have rdiff : radius α - dist x.val z.val ≤ dist x.val y.val := by
    linarith only [ry, dist_triangle y.val x.val z.val, dist_comm y.val x.val]
  have rsum : radius α + dist x.val z.val ≤ 2 * radius α := by linarith only [rx]
  have product := mul_le_mul rdiff rsum
    (add_nonneg (Real.sqrt_nonneg _) dist_nonneg) dist_nonneg
  linarith only [product, dist_sq x z, radius_sq α]

/-- A one-sided difference has at most half the final area budget. -/
theorem cap_loss (α : ℝ) (x y : Center) :
    round.real (cap α x \ cap α y) ≤ radius α * dist x.val y.val / 2 := by
  let upper := min 1 (cos α + radius α * dist x.val y.val)
  have contained : cap α x \ cap α y ⊆ zone x.val (cos α) upper := by
    rintro z ⟨inside, outside⟩
    have height : inner ℝ x.val z.val ≤ 1 := by
      linarith only [dist_sq x z, sq_nonneg (dist x.val z.val)]
    exact ⟨inside, le_min height (height_bound inside outside)⟩
  have le : cos α ≤ upper :=
    le_min (cos_le_one _) (le_add_of_nonneg_right
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg))
  apply (measureReal_mono (μ := round) contained).trans
  rw [RoundCenter.law x.val x.property _ _ (neg_one_le_cos _) le (min_le_left _ _)]
  have up : upper ≤ cos α + radius α * dist x.val y.val := min_le_right _ _
  linarith

variable {b g : Center → ℝ}

theorem integrable_weight (hb : Measurable b) (bounded : ∀ z, |b z| ≤ 1) :
    Integrable b round :=
  Integrable.of_bound hb.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact bounded z))

theorem average_bound (α : ℝ) (bounded : ∀ z, |b z| ≤ 1) (x : Center) :
    |average α b x| ≤ (1 - cos α)/2 := by
  rw [← cap_mass α x, ← one_mul (round.real _), ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (by finiteness)
    (fun z _ => by rw [Real.norm_eq_abs]; exact bounded z)

private theorem half_lip (α : ℝ) (hb : Measurable b)
    (bounded : ∀ z, |b z| ≤ 1) (x y : Center) :
    |average α b x - ∫ z in cap α x ∩ cap α y, b z ∂round| ≤
      radius α * dist x.val y.val / 2 := by
  have meas := (cap_measurable α x).inter (cap_measurable α y)
  have eq : cap α x \ (cap α x ∩ cap α y) = cap α x \ cap α y := by
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  unfold average
  rw [← setIntegral_sdiff meas (integrable_weight hb bounded).integrableOn inter_subset_left,
    eq, ← Real.norm_eq_abs]
  apply le_trans (norm_setIntegral_le_of_norm_le_const (by finiteness) (C := 1)
    (fun z _ => by rw [Real.norm_eq_abs]; exact bounded z))
  rw [one_mul]
  exact cap_loss _ _ _

/-- Exact chord-radius Lipschitz estimate for a signed cap average. -/
theorem chord_lip (α : ℝ) (hb : Measurable b)
    (bounded : ∀ z, |b z| ≤ 1) (x y : Center) :
    |average α b x - average α b y| ≤ radius α * dist x.val y.val := by
  have hx := half_lip α hb bounded x y
  have hy := half_lip α hb bounded y x
  rw [inter_comm, dist_comm y.val x.val] at hy
  obtain ⟨xl, xu⟩ := abs_le.mp hx
  obtain ⟨yl, yu⟩ := abs_le.mp hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem lip {α : ℝ} (ha : 0 ≤ α) (hb : Measurable b)
    (bounded : ∀ z, |b z| ≤ 1) (x y : Center) :
    |average α b x - average α b y| ≤ α * dist x.val y.val :=
  (chord_lip α hb bounded x y).trans
    (mul_le_mul_of_nonneg_right (radius_le ha) dist_nonneg)

theorem lipschitz {α : ℝ} (ha : 0 ≤ α) (hb : Measurable b)
    (bounded : ∀ z, |b z| ≤ 1) :
    LipschitzWith ⟨α, ha⟩ (average α b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact lip ha hb bounded x y

/-! ## Fubini and selection of the weight -/

private def hits (α : ℝ) : Set (Center × Center) :=
  {q | cos α ≤ inner ℝ q.1.val q.2.val}

private theorem measurable_hits (α : ℝ) : MeasurableSet (hits α) :=
  (isClosed_le continuous_const
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))).measurableSet

private theorem swap_hit (α : ℝ) (x z : Center) :
    (x,z) ∈ hits α ↔ x ∈ cap α z := by
  change cos α ≤ inner ℝ x.val z.val ↔ cos α ≤ inner ℝ z.val x.val
  rw [real_inner_comm]

theorem average_measurable (α : ℝ) (hg : Measurable g) :
    Measurable (average α g) := by
  have m := (hg.comp measurable_snd).indicator (measurable_hits α)
  have id : average α g = fun x => ∫ z,
      (hits α).indicator (g ∘ Prod.snd) (x,z) ∂round := by
    funext x
    rw [average, ← integral_indicator (cap_measurable α x)]
    rfl
  rw [id]
  exact (m.stronglyMeasurable.integral_prod_right' (ν := round)).measurable

/-- The symmetric cap kernel transfers the integral from a smoothed
weight to the cap integrals of an arbitrary integrable density. -/
theorem pairing (α : ℝ) (hb : Integrable b round) (hg : Integrable g round) :
    (∫ x, average α b x * g x ∂round) = ∫ z, b z * average α g z ∂round := by
  let F : Center → Center → ℝ := fun x z =>
    (hits α).indicator (fun q => g q.1 * b q.2) (x,z)
  have hF : Integrable (Function.uncurry F) (round.prod round) :=
    (hg.mul_prod hb).indicator (measurable_hits α)
  have lhs (x : Center) : (∫ z, F x z ∂round) = average α b x * g x := by
    rw [mul_comm, average, ← integral_const_mul, ← integral_indicator (cap_measurable α x)]
    rfl
  have rhs (z : Center) : (∫ x, F x z ∂round) = b z * average α g z := by
    rw [mul_comm, average, ← integral_mul_const, ← integral_indicator (cap_measurable α z)]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    by_cases h : (x, z) ∈ hits α
    · rw [indicator_of_mem h, indicator_of_mem ((swap_hit α x z).mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (swap_hit α x z).mpr h)]
  have eq := integral_integral_swap hF
  simp_rw [lhs, rhs] at eq
  exact eq

/-- The sign of the cap integral on the good set, zero off that set.
At a zero of the integral either sign works. -/
def weight (α : ℝ) (g : Center → ℝ) (good : Set Center) : Center → ℝ :=
  good.indicator (fun z => if 0 ≤ average α g z then 1 else -1)

theorem weight_measurable (α : ℝ) (hg : Measurable g) {good : Set Center}
    (hm : MeasurableSet good) : Measurable (weight α g good) := by
  apply Measurable.indicator _ hm
  exact Measurable.ite (measurableSet_le measurable_const (average_measurable α hg))
    measurable_const measurable_const

theorem weight_bound (α : ℝ) (g : Center → ℝ) (good : Set Center) (z : Center) :
    |weight α g good z| ≤ 1 := by
  unfold weight
  by_cases h : z ∈ good
  · rw [indicator_of_mem h]
    split <;> norm_num
  · rw [indicator_of_notMem h]
    norm_num

theorem signed_pairing (α : ℝ) (hg : Measurable g) (ig : Integrable g round)
    {good : Set Center} (hm : MeasurableSet good) :
    (∫ x, average α (weight α g good) x * g x ∂round) =
      ∫ z in good, |average α g z| ∂round := by
  have hb := integrable_weight (weight_measurable α hg hm) (weight_bound α g good)
  rw [pairing α hb ig, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with z
  unfold weight
  by_cases h : z ∈ good
  · rw [indicator_of_mem h, indicator_of_mem h]
    split
    · rename_i pos
      rw [one_mul, abs_of_nonneg pos]
    · rename_i neg
      rw [neg_one_mul, abs_of_neg (lt_of_not_ge neg)]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

/-- The paper uses an open cap. The boundary latitude has measure zero. -/
theorem average_open (α : ℝ) (g : Center → ℝ) (x : Center) :
    average α g x = ∫ z in openCap x.val (cos α), g z ∂round := by
  have sub : openCap x.val (cos α) ⊆ cap α x := fun z hz =>
    (show cos α < inner ℝ x.val z.val from hz).le
  have mass : round.real (cap α x) = round.real (openCap x.val (cos α)) := by
    rw [cap_mass, open_mass x.property (neg_one_le_cos _) (cos_le_one _)]
  apply setIntegral_congr_set
  symm
  apply ae_eq_of_subset_of_measure_ge sub _
    (openCap_measurable _ _).nullMeasurableSet (by finiteness)
  exact ((ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp mass.le)

theorem average_integrable (α : ℝ) (ig : Integrable g round) :
    Integrable (average α g) round := by
  have one : Integrable (fun _ : Center => (1 : ℝ)) round := integrable_const _
  have joint := (one.mul_prod ig).indicator (measurable_hits α)
  simp only [one_mul] at joint
  have id : average α g = fun x => ∫ z,
      (hits α).indicator (fun q => g q.2) (x,z) ∂round := by
    funext x
    rw [average, ← integral_indicator (cap_measurable α x)]
    rfl
  rw [id]
  exact joint.integral_prod_left

/-- A quantized cap integral supplies a single bounded weight producing
both the Lipschitz bound and a positive pairing with the density. The
link to the geometric connection through Stokes is an explicit input. -/
theorem quantized_test {α : ℝ} (ha : 0 ≤ α) (hs : α ≤ 1/10)
    (hg : Measurable g) (ig : Integrable g round) {good : Set Center}
    (hm : MeasurableSet good)
    (quant : ∀ z ∈ good, ∃ k : ℤ,
      |average α g z| = |(k : ℝ) * (π/3) - 2*π*cos α|) :
    ∃ b : Center → ℝ, Measurable b ∧ (∀ z, |b z| ≤ 1) ∧
      LipschitzWith ⟨α, ha⟩ (average α b) ∧
      round.real good * α^2 ≤ ∫ x, average α b x * g x ∂round := by
  have hb := weight_measurable α hg hm
  have bound := weight_bound α g good
  refine ⟨weight α g good, hb, bound, lipschitz ha hb bound, ?_⟩
  rw [signed_pairing α hg ig hm, show round.real good * α^2 =
    (∫ _ in good, α^2 ∂round) from (setIntegral_const _).symm]
  apply setIntegral_mono_on integrableOn_const (average_integrable α ig).abs.integrableOn hm
  intro z hz
  obtain ⟨k, hk⟩ := quant z hz
  rw [hk]
  exact holonomy_gap ha hs k

end CapLip
end Thomson
