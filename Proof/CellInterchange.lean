module

public import CellHeatTail

@[expose] public section

/-!
# Heat representation for averaged planar Coulomb interactions

The time-integrable heat envelope first gives absolute integrability
on the product. In particular almost every spatial section has a finite
heat integral. Since a zero displacement would contribute the divergent
integral of the inverse square root, this also proves that coincidences
are null, with no additional atomlessness hypothesis.
-/
noncomputable section
namespace Thomson.Competitor.Planar

open Real MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : Strain} {f : X → Vec}

theorem gauss_map_joint (g : Strain) (mf : Measurable f) :
    Measurable (fun p : ℝ × X => gauss g p.1 (f p.2)) := by
  have h : Continuous (fun p : ℝ × Vec => gauss g p.1 p.2) := by
    unfold gauss quad
    fun_prop
  exact h.measurable.comp (measurable_fst.prodMk (mf.comp measurable_snd))

theorem gauss_map_le_one (hg : g.norm2 ≤ 1/16) {t : ℝ} (ht : 0 < t) (v : Vec) :
    gauss g t v ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hq : 0 ≤ quad g v :=
    (div_nonneg (quad_zero_nonneg v) (by norm_num : (0:ℝ) ≤ 2)).trans (quad_bounds hg v).1
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ht.le) hq

theorem gauss_map_integrable [IsFiniteMeasure μ] (hg : g.norm2 ≤ 1/16)
    (mf : Measurable f) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => gauss g t (f x)) μ := by
  have hm : Measurable (fun x => gauss g t (f x)) :=
    (gauss_map_joint g mf).comp (measurable_const.prodMk measurable_id)
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ gauss g t (f x) from Real.exp_nonneg _)]
  exact gauss_map_le_one hg ht _

private theorem nonzero_of_section {v : Vec}
    (hi : IntegrableOn (fun t => gauss g t v / √t) (Ioi (0:ℝ))) : v ≠ 0 := by
  intro hv
  subst v
  apply not_integrableOn_Ioi_rpow (-(1/2:ℝ))
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro t ht
  change gauss g t 0 / √t = t ^ (-(1/2:ℝ))
  rw [Real.rpow_neg (mem_Ioi.mp ht).le, ← Real.sqrt_eq_rpow]
  simp [gauss, quad, one_div]

variable [IsProbabilityMeasure μ]

theorem heat_interchange (hg : g.norm2 ≤ 1/16) (mf : Measurable f)
    (mass : ∀ t : ℝ, 0 < t → (∫ x, gauss g t (f x) ∂μ) ≤ 1/t) :
    IntegrableOn (fun t : ℝ => (∫ x, gauss g t (f x) ∂μ) / √t) (Ioi 0) ∧
    Integrable (fun x => kernel g (f x)) μ ∧
    (∫ t in Ioi (0:ℝ), (∫ x, gauss g t (f x) ∂μ) / √t) =
      ∫ x, kernel g (f x) ∂μ := by
  have hm := gauss_map_joint g mf
  have meas : Measurable (fun t => ∫ x, gauss g t (f x) ∂μ) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have ht : IntegrableOn (fun t : ℝ => (∫ x, gauss g t (f x) ∂μ) / √t) (Ioi 0) := by
    refine heat_integrable meas (fun _ _ => integral_nonneg fun _ => Real.exp_nonneg _) ?_ mass
    intro t hp
    have h := integral_mono (gauss_map_integrable (μ := μ) hg mf hp)
      (integrable_const (1:ℝ)) (fun x => gauss_map_le_one hg hp (f x))
    simpa using h
  let F := fun t x => gauss g t (f x) / √t
  have prod : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod μ) := by
    have m : Measurable (Function.uncurry F) := hm.div measurable_fst.sqrt
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hp
      exact (gauss_map_integrable (μ := μ) hg mf hp).div_const (√t)
    · have nn : ∀ t x, 0 ≤ F t x := fun _ _ =>
        div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
      simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (nn _ _)]
      simp only [F, integral_div]
      exact ht
  have eq : (fun x => ∫ t in Ioi (0:ℝ), F t x) =ᵐ[μ] fun x => kernel g (f x) := by
    filter_upwards [prod.prod_left_ae] with x hx
    exact gauss_integral hg (nonzero_of_section hx)
  refine ⟨ht, prod.integral_prod_right.congr eq, ?_⟩
  calc
    _ = ∫ t in Ioi (0:ℝ), ∫ x, F t x ∂μ := by simp only [F, integral_div]
    _ = _ := (integral_integral_swap prod).trans (integral_congr_ae eq)

end Thomson.Competitor.Planar

