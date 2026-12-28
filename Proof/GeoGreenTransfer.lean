module

public import GeoDiskMoment
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Transfer of pair estimates to the metric of a smoothed map

All kernels are evaluated against a fixed finite measure. The first and second
derivatives of the averaging kernel have zero integral. Polarization bounds the
difference of metric components and their derivatives by a weighted pair error.
The scale factors are kept explicit to avoid introducing extra powers of the radius.
-/

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set

variable {α : Type*} [MeasurableSpace α]

/-- A signed kernel, such as a first or second derivative of a normalized average. -/
structure Test (μ : Measure α) (B : ℝ) (f : α → ℝ) : Prop where
  measurable : AEStronglyMeasurable f μ
  bound : ∀ᵐ x ∂μ, |f x| ≤ B
  zero : (∫ x, f x ∂μ) = 0

structure PairCost (μ : Measure α) (Y Z : α → Plane) (B : ℝ) : Prop where
  int : Integrable (fun z => pair Y z - pair Z z) (μ.prod μ)
  bound : (∫ z, |pair Y z - pair Z z| ∂μ.prod μ) ≤ B

def metric (μ : Measure α) (Y : α → Plane) (f g : α → ℝ) : ℝ :=
  dot (moment μ f Y) (moment μ g Y)

/-- The derivative indexed by k has f, g from the two first derivatives
and F, G from the respective second derivatives in direction k. -/
def metricDeriv (μ : Measure α) (Y : α → Plane) (f g F G : α → ℝ) : ℝ :=
  metric μ Y F g + metric μ Y f G

variable {μ : Measure α} {A B C D ℓ E : ℝ} {f g F G : α → ℝ} {Y Z : α → Plane}

theorem Test.localize (h : Test μ B f) {s : Set α}
    (hs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) : Test (μ.restrict s) B f :=
  ⟨h.measurable.restrict, ae_restrict_of_ae h.bound,
    (setIntegral_eq_integral_of_ae_compl_eq_zero hs).trans h.zero⟩

theorem moment_localize (Y : α → Plane) {s : Set α}
    (hs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    moment (μ.restrict s) f Y = moment μ f Y := by
  have e (p : Plane → ℝ) :
      (∫ x in s, f x * p (Y x) ∂μ) = ∫ x, f x * p (Y x) ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hs] with x hx hn
    rw [hx hn, zero_mul]
  exact Prod.ext (e Prod.fst) (e Prod.snd)

theorem metric_localize (Y : α → Plane) {s : Set α}
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hg : ∀ᵐ x ∂μ, x ∉ s → g x = 0) :
    metric (μ.restrict s) Y f g = metric μ Y f g := by
  rw [metric, moment_localize _ hf, moment_localize _ hg]
  rfl

theorem Test.moments (h : Test μ B f) (hy : Moments μ (fun _ => 1) Y) :
    Moments μ f Y := by
  obtain ⟨i, x, y, s⟩ := hy
  simp only [one_mul] at x y s
  have b : ∀ᵐ p ∂μ, ‖f p‖ ≤ B := h.bound
  exact ⟨by simpa only [mul_one] using i.bdd_mul h.measurable b,
    x.bdd_mul h.measurable b, y.bdd_mul h.measurable b, s.bdd_mul h.measurable b⟩

variable [IsFiniteMeasure μ]

theorem two_metric (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : Moments μ (fun _ => 1) Y) (hz : Moments μ (fun _ => 1) Z)
    (hf : Test μ A f) (hg : Test μ B g) (h : PairCost μ Y Z D) :
    2 * |metric μ Y f g - metric μ Z f g| ≤ A * B * D := by
  refine (kernel_transfer (hf.moments hz) (hg.moments hz)
    (hf.moments hy) (hg.moments hy) hf.zero hg.zero h.int (C := A*B) ?_).trans
      (mul_le_mul_of_nonneg_left h.bound (mul_nonneg ha hb))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.bound,
    Measure.quasiMeasurePreserving_snd.ae hg.bound] with z h₁ h₂
  rw [abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ha

/-- The weighted metric difference and its scaled derivative cost the same power. -/
theorem metric_transfer (hl : 0 < ℓ) (hc : 0 ≤ C)
    (hy : Moments μ (fun _ => 1) Y) (hz : Moments μ (fun _ => 1) Z)
    (hf : Test μ (C / ℓ^3) f) (hg : Test μ (C / ℓ^3) g)
    (hF : Test μ (C / ℓ^4) F) (hG : Test μ (C / ℓ^4) G)
    (h : PairCost μ Y Z (D * (ℓ^4 * E + ℓ^8))) :
    2 * |metric μ Y f g - metric μ Z f g| ≤ C^2 * D * (ℓ^2 + E / ℓ^2) ∧
    ℓ * |metricDeriv μ Y f g F G - metricDeriv μ Z f g F G| ≤
      C^2 * D * (ℓ^2 + E / ℓ^2) := by
  have h₃ : 0 ≤ C / ℓ^3 := by positivity
  have h₄ : 0 ≤ C / ℓ^4 := by positivity
  constructor
  · refine (two_metric h₃ h₃ hy hz hf hg h).trans_eq ?_
    field_simp
    ring
  · have a := two_metric h₄ h₃ hy hz hF hg h
    have b := two_metric h₃ h₄ hy hz hf hG h
    have e : metricDeriv μ Y f g F G - metricDeriv μ Z f g F G =
        (metric μ Y F g - metric μ Z F g) + (metric μ Y f G - metric μ Z f G) := by
      unfold metricDeriv
      ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hl.le).trans ?_
    have t : |metric μ Y F g - metric μ Z F g| + |metric μ Y f G - metric μ Z f G| ≤
        C / ℓ^4 * (C / ℓ^3) * (D * (ℓ^4 * E + ℓ^8)) := by
      rw [mul_comm (C / ℓ^3) (C / ℓ^4)] at b
      linarith only [a,b]
    refine (mul_le_mul_of_nonneg_left t hl.le).trans_eq ?_
    field_simp
    ring

theorem metric_estimate {b : ℝ} (hl : 0 < ℓ) (hc : 0 ≤ C) (ha : 0 ≤ A) (he : 0 ≤ E)
    (hy : Moments μ (fun _ => 1) Y) (hz : Moments μ (fun _ => 1) Z)
    (hf : Test μ (C / ℓ^3) f) (hg : Test μ (C / ℓ^3) g)
    (hF : Test μ (C / ℓ^4) F) (hG : Test μ (C / ℓ^4) G)
    (h : PairCost μ Y Z (D * (ℓ^4 * E + ℓ^8)))
    (base : |metric μ Z f g - b| + ℓ * |metricDeriv μ Z f g F G| ≤ A * ℓ^2) :
    |metric μ Y f g - b| + ℓ * |metricDeriv μ Y f g F G| ≤
      (3/2 * C^2 * D + A) * (ℓ^2 + E / ℓ^2) := by
  obtain ⟨a,d⟩ := metric_transfer hl hc hy hz hf hg hF hG h
  have m := abs_sub_le (metric μ Y f g) (metric μ Z f g) b
  have t := abs_sub_le (metricDeriv μ Y f g F G) (metricDeriv μ Z f g F G) 0
  simp only [sub_zero] at t
  have n : 0 ≤ A * (E / ℓ^2) := by positivity
  linarith only [n,m,a,d,base,mul_le_mul_of_nonneg_left t hl.le]

end Thomson.DyadicGeo.DiskMoment.Green

