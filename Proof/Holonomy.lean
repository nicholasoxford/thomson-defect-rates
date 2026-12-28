module

public import Absorption
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Pages 5–6 of the tolerance draft. Conditional on quantization of the
connection along good circles, this derives an explicit absolute lower bound
for the period and its average. -/
noncomputable section
namespace Thomson
open Real MeasureTheory Filter Topology

/-- Distance to multiples of π/3. The nearest multiple is 2π. -/
theorem holonomy_gap {α : ℝ} (ha : 0 ≤ α) (hs : α ≤ 1/10) (k : ℤ) :
    α^2 ≤ |(k : ℝ) * (π/3) - 2*π*cos α| := by
  have ap : |α| ≤ π := by rw [abs_of_nonneg ha]; linarith [Real.two_le_pi]
  have low : α^2 ≤ 2*π*(1 - cos α) := by
    have hx := Real.cos_le_one_sub_mul_cos_sq ap
    have aux : 2 / π^2 * α^2 ≤ 1 - cos α := by linarith
    have aux' := mul_le_mul_of_nonneg_left aux (show 0 ≤ 2*π by positivity)
    apply le_trans _ aux'
    rw [show 2*π*(2/π^2*α^2) = (4/π)*α^2 by field_simp; ring]
    exact le_mul_of_one_le_left (sq_nonneg _) ((le_div_iff₀ pi_pos).mpr (by simpa using pi_le_four))
  have high : cos α ≥ 99/100 := by
    have h := Real.cos_two_mul_eq_one_sub (α/2)
    rw [show 2 * (α/2) = α by ring] at h
    nlinarith [Real.sin_sq_le_sq (x := α/2)]
  by_cases hk : 6 ≤ k
  · have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hk' pi_pos.le] :
      α^2 ≤ (k : ℝ)*(π/3) - 2*π*cos α) (le_abs_self _)
  · have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_right hk' pi_pos.le,
      mul_le_mul_of_nonneg_left high pi_pos.le, Real.two_le_pi]


section Probability
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {I : Type} {s : Finset I} {band : I → Set Z} {α w : ℝ}

def allowed (s : Finset I) (band : I → Set Z) : Set Z := (⋃ i ∈ s, band i)ᶜ

theorem allowed_half (ha : 0 ≤ α) (hs : α ≤ 1/10) (hw : 0 ≤ w)
    (meas : ∀ i ∈ s, MeasurableSet (band i))
    (area : ∀ i ∈ s, μ.real (band i) ≤ sin α * sin w)
    (small : (s.card : ℝ) * (α*w) ≤ 1/2) :
    1/2 ≤ μ.real (allowed s band) := by
  have hu := s.measurableSet_biUnion meas
  rw [allowed, probReal_compl_eq_one_sub hu]
  have le : sin α * sin w ≤ α * w := by
    have a := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.two_le_pi])
    exact (mul_le_mul_of_nonneg_left (Real.sin_le hw) a).trans
      (mul_le_mul_of_nonneg_right (Real.sin_le ha) hw)
  have bound : μ.real (⋃ i ∈ s, band i) ≤ 1/2 := by
    apply (measureReal_biUnion_finset_le s band).trans
    apply (Finset.sum_le_sum (fun i hi => (area i hi).trans le)).trans
    simpa using small
  linarith

theorem averaged_gap {f : Z → ℝ}
    (ha : 0 ≤ α) (hs : α ≤ 1/10) (hw : 0 ≤ w)
    (meas : ∀ i ∈ s, MeasurableSet (band i))
    (area : ∀ i ∈ s, μ.real (band i) ≤ sin α * sin w)
    (small : (s.card : ℝ) * (α*w) ≤ 1/2)
    (integrable : IntegrableOn (fun z => |f z|) (allowed s band) μ)
    (quantized : ∀ z ∈ allowed s band, ∃ k : ℤ, f z = (k : ℝ) * (π/3) - 2*π*cos α) :
    (1/2) * α^2 ≤ ∫ z in allowed s band, |f z| ∂μ := by
  have half := allowed_half ha hs hw meas area small
  calc
    _ ≤ μ.real (allowed s band) * α^2 := mul_le_mul_of_nonneg_right half (sq_nonneg _)
    _ = ∫ _ in allowed s band, α^2 ∂μ := (setIntegral_const _).symm
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const) integrable
        (s.measurableSet_biUnion meas).compl
      intro z hz
      obtain ⟨k, hk⟩ := quantized z hz
      rw [hk]
      exact holonomy_gap ha hs k

end Probability


/-- Unit directions for the centers of testing circles. -/
abbrev Center := {p : Point // ‖p‖ = 1}
 
local instance centerMeas : MeasurableSpace Center := borel Center
local instance centerBorel : BorelSpace Center := ⟨rfl⟩

def zone (p : Point) (a b : ℝ) : Set Center :=
  {z | inner ℝ p z.val ∈ Set.Icc a b}

/-- Normalized area on the unit sphere has uniform height in any direction.
This marginal distribution is an explicit geometric hypothesis. -/
def RoundLaw (μ : Measure Center) : Prop :=
  ∀ p : Point, ‖p‖ = 1 → ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
    μ.real (zone p a b) = (b - a) / 2

def belt (α w : ℝ) (p : Point) := zone p (cos (α + w)) (cos (α - w))

theorem belt_measurable (α w : ℝ) (p : Point) : MeasurableSet (belt α w p) := by
  have hc : Continuous (fun z : Center => inner ℝ p z.val) :=
    continuous_const.inner continuous_subtype_val
  exact (isClosed_Icc.preimage hc).measurableSet

theorem belt_area {μ : Measure Center} (law : RoundLaw μ) {p : Point} (hp : ‖p‖ = 1)
    {α w : ℝ} (hw : 0 ≤ w) (le : w ≤ α) (hs : α ≤ 1/10) :
    μ.real (belt α w p) = sin α * sin w := by
  have mono : cos (α+w) ≤ cos (α-w) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi]) (by linarith)
  rw [belt, law p hp _ _ (neg_one_le_cos _) mono (cos_le_one _),
    Real.cos_sub, Real.cos_add]
  ring


/-- For each n, a finite set of marked sites and a scalar period function.
Quantization is required only where the circle misses the forbidden belts.
The last inequality is the missing upper estimate for the mean absolute
period, after inserting the two shell norms. -/
def CircleEstimate : Prop :=
  ∃ μ : Measure Center, IsProbabilityMeasure μ ∧ RoundLaw μ ∧
  ∃ C A H c₅ δ : ℝ, 0 < C ∧ 0 < A ∧ 0 < H ∧ 0 < c₅ ∧ c₅ ≤ 1/10 ∧ 0 < δ ∧
    A * c₅ * (5*H) ≤ 1/2 ∧ 5*H*δ ≤ c₅ ∧
    ∀ j : ℕ, ∀ᶠ n in atTop, ∀ (x : Ground n) (η : ℝ), 0 < η → η ≤ δ →
      let r : ℝ := R n x η
      let d := excess r (h n)
      let α := c₅ / d
      let w := 5*H*h n
      d * h n ≤ δ →
      ∃ (s : Finset (Fin n)) (f : Center → ℝ), (s.card : ℝ) ≤ A*r ∧
        let good := allowed s (fun i => belt α w (x.val i))
        IntegrableOn (fun z => |f z|) good μ ∧
        (∀ z ∈ good, ∃ k : ℤ, f z = (k : ℝ) * (π/3) - 2*π*cos α) ∧
        (∫ z in good, |f z| ∂μ) ≤ C * (√α * Dyadic.linear r (h n) η H j +
          α * Dyadic.squares r (h n) η H j)

theorem CircleEstimate.dyadic (input : CircleEstimate) : DyadicEstimate := by
  obtain ⟨μ, prob, round, C, A, H, c₅, δ, hC, hA, hH, hc, hs, hδ, cap, width, estimates⟩ := input
  let : IsProbabilityMeasure μ := prob
  refine ⟨1/2, C, c₅, H, δ, by norm_num, hC, hc, by linarith, hH, hδ, ?_⟩
  intro j
  filter_upwards [estimates j, eventually_gt_atTop 0] with n data hn
  intro x η he he' r d α hd
  obtain ⟨s, f, card, integrable, quant, upper⟩ := data x η he he' hd
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have ha : 0 < α := div_pos hc hd0
  have αsmall : α ≤ 1/10 := (div_le_self hc.le hd1).trans hs
  let w := 5*H*h n
  have ht := h_pos hn
  have hw : 0 ≤ w := by unfold w; positivity
  have le : w ≤ α := by
    apply (le_div_iff₀ hd0).mpr
    calc
      w*d = 5*H*(d*h n) := by unfold w; ring
      _ ≤ 5*H*δ := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ c₅ := width
  have budget : (s.card : ℝ) * (α*w) ≤ 1/2 := by
    have hr : r*h n ≤ d := le_max_right _ _
    calc
      _ ≤ (A*r) * (α*w) := mul_le_mul_of_nonneg_right card (mul_nonneg ha.le hw)
      _ = A*c₅*(5*H) * (r*h n/d) := by unfold α w; ring
      _ ≤ A*c₅*(5*H) := mul_le_of_le_one_right (by positivity) ((div_le_one hd0).mpr hr)
      _ ≤ 1/2 := cap
  have area : ∀ i ∈ s, μ.real (belt α w (x.val i)) ≤ sin α * sin w :=
    fun i _ => (belt_area round (x.property.1.2 i) hw le αsmall).le
  exact (averaged_gap (s := s) (band := fun i => belt α w (x.val i)) (f := f) ha.le
    αsmall hw (fun _ _ => belt_measurable _ _ _) area budget integrable quant).trans upper

end Thomson
