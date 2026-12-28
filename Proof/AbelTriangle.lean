module

public import AbelBetaMap

@[expose] public section

/-!
# Interchanging two right-sided Abel integrals

For t ≥ s the second inverse square root vanishes in Lean's convention.
The extension by zero to a square permits a direct Fubini argument.
The beta identity gives an integrable constant for the column masses.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter

variable {a b : ℝ} {G : ℝ → ℝ → ℝ}

private theorem restrict_interval {l u : ℝ} {f : ℝ → ℝ}
    (sub : Ioo l u ⊆ Ioo a b) (out : ∀ t ∈ Ioo a b, t ∉ Ioo l u → f t = 0) :
    (∫ t in Ioo a b, f t) = (∫ t in Ioo l u, f t) ∧
    (IntegrableOn f (Ioo l u) → IntegrableOn f (Ioo a b)) := by
  have eq : EqOn f ((Ioo l u).indicator f) (Ioo a b) := by
    intro t ht
    by_cases inside : t ∈ Ioo l u
    · rw [indicator_of_mem inside]
    · rw [indicator_of_notMem inside,out t ht inside]
  refine ⟨?_,fun hi => (integrableOn_congr_fun eq measurableSet_Ioo).mpr
    (hi.integrable_indicator measurableSet_Ioo).integrableOn⟩
  rw [setIntegral_congr_fun measurableSet_Ioo eq,setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right sub]

theorem betaKernel_zero {s t : ℝ} (a : ℝ) (le : s ≤ t) : betaKernel a s t = 0 := by
  rw [betaKernel,sqrt_eq_zero_of_nonpos (sub_nonpos.mpr le),inv_zero,mul_zero]

private theorem beta_column {s : ℝ} (hs : s ∈ Ioo a b) :
    (∫ t in Ioo a b, betaKernel a s t) = π ∧ IntegrableOn (betaKernel a s) (Ioo a b) := by
  have cut := restrict_interval (f := betaKernel a s)
    (Ioo_subset_Ioo le_rfl hs.2.le : Ioo a s ⊆ Ioo a b)
    (fun _ ht out => betaKernel_zero a (le_of_not_gt (fun lt => out ⟨ht.1,lt⟩)))
  exact ⟨cut.1.trans (beta_integral hs.1),cut.2 (beta_integrable hs.1)⟩

private theorem triangle_kernel (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => betaKernel a p.2 p.1)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  have meas : Measurable (fun p : ℝ × ℝ => betaKernel a p.2 p.1) :=
    (continuous_fst.sub continuous_const).sqrt.measurable.inv.mul
      (continuous_snd.sub continuous_fst).sqrt.measurable.inv
  refine (integrable_prod_iff' meas.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (beta_column hs).2
  · have hi : IntegrableOn (fun _ => π) (Ioo a b) := integrableOn_const measure_Ioo_lt_top.ne
    refine Integrable.congr hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have nn (t : ℝ) : 0 ≤ betaKernel a s t := by unfold betaKernel; positivity
    simpa only [Real.norm_of_nonneg (nn _)] using (beta_column hs).1.symm

theorem triangle_product (hg : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    Integrable (fun p : ℝ × ℝ => betaKernel a p.2 p.1 * G p.1 p.2)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have sub : Ioo a b ×ˢ Ioo a b ⊆ Icc a b ×ˢ Icc a b :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  refine Integrable.mul_bdd (c := C) (g := Function.uncurry G) (triangle_kernel a b) ?_ ?_
  · rw [Measure.prod_restrict]
    exact (hg.mono sub).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hC p (sub hp)

private theorem triangle_slice (G : ℝ → ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    (∫ s in Ioo a b, betaKernel a s t * G t s) =
      (√(t-a))⁻¹ * ∫ s in Ioo t b, (√(s-t))⁻¹ * G t s := by
  have cut := restrict_interval (f := fun s => betaKernel a s t * G t s)
    (Ioo_subset_Ioo ht.1.le le_rfl : Ioo t b ⊆ Ioo a b) (by
      intro s hs out
      rw [betaKernel_zero a (le_of_not_gt (fun lt => out ⟨lt,hs.2⟩)),zero_mul])
  rw [cut.1]
  simp only [betaKernel,mul_assoc,integral_const_mul]

theorem triangle_integrable (_h : a < b)
    (hg : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    IntegrableOn (fun t => (√(t-a))⁻¹ * ∫ s in Ioo t b, (√(s-t))⁻¹ * G t s) (Ioo a b) := by
  refine (triangle_product hg).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact triangle_slice G ht

theorem triangle_swap (_h : a < b)
    (hg : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    (∫ t in Ioo a b, (√(t-a))⁻¹ * ∫ s in Ioo t b, (√(s-t))⁻¹ * G t s) =
      ∫ s in Ioo a b, ∫ t in Ioo a s, betaKernel a s t * G t s := by
  let H := fun t s => betaKernel a s t * G t s
  calc
    _ = ∫ t in Ioo a b, ∫ s in Ioo a b, H t s :=
      setIntegral_congr_fun measurableSet_Ioo (fun _ ht => (triangle_slice G ht).symm)
    _ = ∫ s in Ioo a b, ∫ t in Ioo a b, H t s :=
      integral_integral_swap (f := H) (triangle_product hg)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      refine (restrict_interval (f := fun t => H t s)
        (Ioo_subset_Ioo le_rfl hs.2.le : Ioo a s ⊆ Ioo a b) ?_).1
      intro t ht out
      unfold H
      rw [betaKernel_zero a (le_of_not_gt (fun lt => out ⟨ht.1,lt⟩)),zero_mul]

end Thomson.Email
