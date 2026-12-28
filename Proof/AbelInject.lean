module

public import AbelTriangle

@[expose] public section

/-!
# The square and injectivity of the right-sided Abel operator

Integrating twice produces the ordinary tail integral times π.
On the interior its derivative is minus π times the input, giving
pointwise uniqueness for continuous profiles.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

def halfAbel (b : ℝ) (g : ℝ → ℝ) (a : ℝ) :=
  ∫ t in Ioo a b, (√(t-a))⁻¹ * g t

variable {a b : ℝ} {g f : ℝ → ℝ}

private theorem abel_continuous_snd (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (Function.uncurry (fun (_ : ℝ) s => g s)) (Icc a b ×ˢ Icc a b) :=
  hg.comp continuous_snd.continuousOn (fun _ h => h.2)

theorem halfAbel_sq_integrable (h : a < b) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun t => (√(t-a))⁻¹ * halfAbel b g t) (Ioo a b) :=
  triangle_integrable h (abel_continuous_snd hg)

theorem halfAbel_sq (h : a < b) (hg : ContinuousOn g (Icc a b)) :
    halfAbel b (halfAbel b g) a = π * ∫ s in Ioo a b, g s := by
  refine (triangle_swap h (abel_continuous_snd hg)).trans ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [integral_mul_const,beta_integral hs.1]

theorem halfAbel_sq_deriv (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (halfAbel b (halfAbel b g)) (π * (-g t)) t := by
  have hi : IntervalIntegrable g volume t b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2.le]
    exact hg.mono (Icc_subset_Icc_left ht.1.le)
  have hd := intervalIntegral.integral_hasDerivAt_left hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) _ ht)
    (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
  apply (hd.const_mul π).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  rw [halfAbel_sq hu.2 (hg.mono (Icc_subset_Icc_left hu.1.le)),
    intervalIntegral.integral_of_le hu.2.le,setIntegral_congr_set Ioo_ae_eq_Ioc]

theorem halfAbel_injective (hg : ContinuousOn g (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (eq : ∀ t ∈ Ioo a b, halfAbel b g t = halfAbel b f t) : EqOn g f (Ioo a b) := by
  intro t ht
  have same : halfAbel b (halfAbel b g) =ᶠ[𝓝 t] halfAbel b (halfAbel b f) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact congrArg ((√(r-u))⁻¹ * ·) (eq r ⟨hu.1.trans hr.1,hr.2⟩)
  have der := (halfAbel_sq_deriv hg ht).unique
    ((halfAbel_sq_deriv hf ht).congr_of_eventuallyEq same)
  exact neg_injective (mul_left_cancel₀ pi_pos.ne' der)

end Thomson.Email
