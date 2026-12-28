module

public import AtlasDebit
public import AtlasRows

@[expose] public section

/-!
# Pulling a spherical interaction back to two copies of the planar cell

The coordinates need only be measurable and have the prescribed area
laws. The spherical shell bound supplies integrability even for the same
cell in both variables. No disjointness of the two cell images is used.
-/
noncomputable section
namespace Thomson.Competitor
open MeasureTheory Planar
attribute [local instance] sphereMeas sphereBorel

def patchKernel (n : ℕ) (X Y : Vec → Center) (u v : Vec) :=
  K (X u) (Y v) / radius n

variable {n k : ℕ} {D S : ℝ} {X Y : Vec → Center}

private theorem patch_single {ν : Measure Center} (dom : ν ≤ area n)
    (hy : MeasurePreserving Y centered ν) (z : Center) :
    Integrable (fun y => K z (Y y)) centered ∧
      (∫ y, K z (Y y) ∂centered) = pot ν z := by
  have m : Measurable (K z) := by
    change Measurable (fun y : Center => (dist z.val y.val)⁻¹)
    exact (continuous_const.dist continuous_subtype_val).measurable.inv
  refine ⟨hy.integrable_comp_of_integrable ((area_int z n).mono_measure dom), ?_⟩
  rw [← integral_map hy.measurable.aemeasurable m.aestronglyMeasurable, hy.map_eq]
  rfl

private theorem patch_double {μ ν : Measure Center} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (dom : ν ≤ area n) (hx : MeasurePreserving X centered μ)
    (hy : MeasurePreserving Y centered ν) :
    Integrable (fun z : Vec × Vec => K (X z.1) (Y z.2)) (centered.prod centered) ∧
      (∫ z : Vec × Vec, K (X z.1) (Y z.2) ∂centered.prod centered) = pairing μ ν := by
  let := centered_prob
  have hp : Integrable (Function.uncurry K) (μ.prod ν) := by
    refine (integrable_prod_iff K_meas.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Filter.Eventually.of_forall fun z => (area_int z n).mono_measure dom
    · simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (K_nonneg _ _)]
      exact pot_int dom
  have map : MeasurePreserving (Prod.map X Y) (centered.prod centered) (μ.prod ν) := by
    refine ⟨hx.measurable.prodMap hy.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ hx.measurable hy.measurable, hx.map_eq, hy.map_eq]
  refine ⟨map.integrable_comp_of_integrable hp, ?_⟩
  change (∫ z, Function.uncurry K (Prod.map X Y z) ∂centered.prod centered) = _
  rw [← integral_map map.measurable.aemeasurable K_meas.aestronglyMeasurable, map.map_eq,
    integral_prod _ hp]
  rfl

theorem patch_kernel {q : Cells n k D S} {i j : Fin k}
    (mx : Measurable X) (my : Measurable Y)
    (xo : X 0 = q.sites i) (yo : Y 0 = q.sites j)
    (hx : centered.map X = (area n).restrict (q.cell i))
    (hy : centered.map Y = (area n).restrict (q.cell j)) :
    NeutralIntegrable centered (patchKernel n X Y) ∧
      neutral centered (patchKernel n X Y) = entry q i j := by
  let μ := fun l => (area n).restrict (q.cell l)
  have prob (l) : IsProbabilityMeasure (μ l) := ⟨(Measure.restrict_apply_univ _).trans (q.mass l)⟩
  have dom (l) : μ l ≤ area n := Measure.restrict_le_self
  have px : MeasurePreserving X centered (μ i) := ⟨mx,hx⟩
  have py : MeasurePreserving Y centered (μ j) := ⟨my,hy⟩
  obtain ⟨ir,er⟩ := patch_single (dom j) py (X 0)
  obtain ⟨il,el⟩ := patch_single (dom i) px (Y 0)
  obtain ⟨ib,eb⟩ := patch_double (dom j) px py
  have swap : (fun x => K (X x) (Y 0)) = fun x => K (Y 0) (X x) :=
    funext fun x => K_symm _ _
  refine ⟨⟨ir.div_const _,?_,ib.div_const _⟩,?_⟩
  · have int : Integrable (fun x => K (X x) (Y 0)) centered := swap.symm ▸ il
    exact int.div_const _
  · have left : (∫ x, K (X x) (Y 0) ∂centered) = pot (μ i) (Y 0) := by rw [swap,el]
    unfold neutral patchKernel
    rw [integral_div, integral_div, integral_div, er, left, eb, xo, yo]
    change K (q.sites i) (q.sites j) / radius n - _ - _ + _ =
      debit q.sites μ i j / radius n
    rw [debit,add_div,sub_div,sub_div]

end Thomson.Competitor
