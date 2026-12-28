module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import CellMassMap
public import CellLaw
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# A parallelogram cell and its integer translates

The half-open unit square has one representative for each class in
the quotient by the integer lattice. In the triangular basis this
partitions the plane into translates of a single cell.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory Set

theorem latticeMap_continuous : Continuous latticeMap := by
  unfold latticeMap
  fun_prop

theorem latticeMap_add (x y : Vec) :
    latticeMap (x+y) = latticeMap x + latticeMap y := by
  ext <;> simp [latticeMap] <;> ring

theorem latticeMap_index (i : Index) : latticeMap ((i.1:ℝ),(i.2:ℝ)) = node i := rfl

private def box : Set Vec := Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1

private theorem box_meas : MeasurableSet box := measurableSet_Ico.prod measurableSet_Ico

def para : Measure Vec := (volume.restrict (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)).map latticeMap

theorem para_prob : IsProbabilityMeasure para := by
  constructor
  rw [para,Measure.map_apply latticeMap_continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Ico]

theorem para_bounded : ∃ R : ℝ, 1 ≤ R ∧ ∀ᵐ y ∂para, quad Strain.zero y ≤ R := by
  have c : Continuous (quad Strain.zero) := by unfold quad; fun_prop
  have k : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨R,hR⟩ := k.bddAbove_image (c.comp latticeMap_continuous).continuousOn
  refine ⟨max 1 R, le_max_left _ _, ?_⟩
  rw [para,ae_map_iff latticeMap_continuous.aemeasurable
    (measurableSet_le c.measurable measurable_const)]
  filter_upwards [ae_restrict_mem box_meas] with x hx
  exact le_trans (hR ⟨x, ⟨Ico_subset_Icc_self hx.1, Ico_subset_Icc_self hx.2⟩, rfl⟩)
    (le_max_right _ _)

private def offset (i : Index) : Vec := ((i.1:ℝ),(i.2:ℝ))
private def rect (i : Index) : Set Vec := (fun x => x - offset i) ⁻¹' box

private theorem rect_meas (i : Index) : MeasurableSet (rect i) :=
  box_meas.preimage (measurable_id.sub measurable_const)

private theorem rect_floor (x : Vec) (i : Index) :
    x ∈ rect i ↔ (⌊x.1⌋,⌊x.2⌋) = i := by
  change (x.1 - (i.1:ℝ) ∈ Ico (0:ℝ) 1 ∧ x.2 - (i.2:ℝ) ∈ Ico (0:ℝ) 1) ↔ _
  rw [Prod.ext_iff]
  simp only [mem_Ico,sub_nonneg,sub_lt_iff_lt_add',Int.floor_eq_iff]

private theorem rect_cover : ⋃ i : Index, rect i = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨_,(rect_floor x _).mpr rfl⟩

private theorem rect_disjoint : Pairwise (fun i j => Disjoint (rect i) (rect j)) := by
  intro i j hij
  refine disjoint_left.mpr fun {x} hi hj => ?_
  exact hij (((rect_floor x i).mp hi).symm.trans ((rect_floor x j).mp hj))

private theorem rect_integral (i : Index) (f : Vec → ℝ) :
    (∫ x in box, f (offset i + x)) = ∫ x in rect i, f x := by
  rw [← integral_indicator box_meas, ← integral_indicator (rect_meas i),
    ← integral_add_left_eq_self ((rect i).indicator f) (offset i)]
  apply integral_congr_ae
  filter_upwards with x
  have eq : offset i + x ∈ rect i ↔ x ∈ box := by
    simp only [rect,mem_preimage,add_sub_cancel_left]
  by_cases hx : x ∈ box
  · rw [indicator_of_mem hx,indicator_of_mem (eq.mpr hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt eq.mp hx)]

theorem para_sum {f : Vec → ℝ} (hc : Continuous f) (hi : Integrable (fun x => f (latticeMap x))) :
    HasSum (fun i : Index => ∫ y, f (node i + y) ∂para) (∫ x, f (latticeMap x)) := by
  have h := hasSum_integral_iUnion rect_meas rect_disjoint (hi.integrableOn (s := ⋃ i, rect i))
  rw [rect_cover, setIntegral_univ] at h
  refine h.congr_fun fun i => ?_
  have c : Continuous (fun y : Vec => f (node i + y)) := hc.comp (continuous_const.add continuous_id)
  rw [para,integral_map latticeMap_continuous.aemeasurable c.aestronglyMeasurable,
    ← rect_integral i]
  simp only [latticeMap_add,offset,latticeMap_index,box]

end Thomson.Competitor.Planar
