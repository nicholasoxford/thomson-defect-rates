module

public import HankelPlane

@[expose] public section

/-! # Fubini for the projection of a finite radial mass
The inverse square root is zero when the radicand is nonpositive.
The diagonal has no effect on the Lebesgue integral. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

def abelK (y x : ℝ) := (√(y^2-x^2))⁻¹
def projection (Y : ℝ) (W : ℝ → ℝ) (x : ℝ) :=
  ∫ y in Ioo 0 Y, (y*W y)*abelK y x

theorem abelK_nonneg (y x : ℝ) : 0 ≤ abelK y x := by unfold abelK; positivity

theorem abelK_zero {y x : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) : abelK y x = 0 := by
  rw [abelK,sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hy hx 2)),inv_zero]

variable {Y U V K y : ℝ} {q : ℝ → ℝ}

/-- Extend a row from its genuine support to a fixed rectangular domain. -/
theorem extend_row {g : ℝ → ℝ} (le : V ≤ U)
    (out : ∀ u ∈ Ioo (0:ℝ) U, V ≤ u → g u = 0) :
    (∫ u in Ioo 0 U, g u) = (∫ u in Ioo 0 V, g u) ∧
    (IntegrableOn g (Ioo 0 V) → IntegrableOn g (Ioo 0 U)) := by
  have eq : EqOn g ((Ioo 0 V).indicator g) (Ioo 0 U) := by
    intro u hu
    by_cases h : u < V
    · rw [indicator_of_mem (show u ∈ Ioo 0 V from ⟨hu.1,h⟩)]
    · rw [indicator_of_notMem (fun h' : u ∈ Ioo 0 V => h h'.2),out u hu (le_of_not_gt h)]
  refine ⟨?_,fun hi => (integrableOn_congr_fun eq measurableSet_Ioo).mpr
    (hi.integrable_indicator measurableSet_Ioo).integrableOn⟩
  rw [setIntegral_congr_fun measurableSet_Ioo eq,setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo le_rfl le)]

structure RowsOK (q : ℝ → ℝ) (Y U K : ℝ) : Prop where
  cont : Continuous q
  integ : ∀ y ∈ Ioo 0 Y, IntegrableOn (fun u => abelK y (q u)) (Ioo 0 U)
  bound : ∀ y ∈ Ioo 0 Y, (∫ u in Ioo 0 U, abelK y (q u)) ≤ K

theorem RowsOK.product (ok : RowsOK q Y U K) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 Y)) :
    Integrable (fun p : ℝ × ℝ => g p.1 * abelK p.1 (q p.2))
      ((volume.restrict (Ioo 0 Y)).prod (volume.restrict (Ioo 0 U))) := by
  let μ := volume.restrict (Ioo 0 Y)
  let ν := volume.restrict (Ioo 0 U)
  have hm : Measurable (fun p : ℝ × ℝ => abelK p.1 (q p.2)) :=
    (show Continuous (fun p : ℝ × ℝ => √(p.1^2-(q p.2)^2)) from
      (continuous_fst.pow 2 |>.sub ((ok.cont.comp continuous_snd).pow 2)).sqrt).measurable.inv
  have hi : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * abelK p.1 (q p.2)) (μ.prod ν) :=
    ((Integrable.comp_fst hg ν).aestronglyMeasurable).mul hm.aestronglyMeasurable
  refine (integrable_prod_iff hi).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Integrable.const_mul (ok.integ r hr) _
  · refine (Integrable.mul_const (Integrable.norm hg) K).mono'
      hi.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [norm_mul,integral_const_mul,norm_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_of_nonneg (abelK_nonneg _ _)]
    exact ok.bound _ hr

theorem RowsOK.swap (ok : RowsOK q Y U K) {W : ℝ → ℝ}
    (hg : IntegrableOn (fun y => y*W y) (Ioo 0 Y)) (s : ℝ) :
    (∫ y in Ioo 0 Y, (y*W y) * ∫ u in Ioo 0 U, cos (s*u) * abelK y (q u)) =
    ∫ u in Ioo 0 U, cos (s*u)*projection Y W (q u) := by
  let μ := volume.restrict (Ioo 0 Y)
  let ν := volume.restrict (Ioo 0 U)
  let g := fun y u => cos (s*u)*((y*W y)*abelK y (q u))
  have integ : Integrable (Function.uncurry g) (μ.prod ν) := by
    refine (ok.product hg).bdd_mul (c := 1)
      (f := fun p : ℝ × ℝ => cos (s*p.2))
      (by fun_prop : Continuous (fun p : ℝ × ℝ => cos (s*p.2))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  calc
    _ = ∫ y, ∫ u, g y u ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      exact mul_left_comm _ _ _
    _ = _ := by
      rw [integral_integral_swap integ]
      simp only [g,projection,integral_const_mul,μ,ν]

end Thomson.Email
