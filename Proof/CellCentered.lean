module

public import CellTile

@[expose] public section

/-!
# Recenter the fundamental parallelogram at its lattice node

Moving the reference cell by half of each basis vector changes the
translation parameter of the Gaussian test by a fixed vector.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory

def centered : Measure Vec := para.map (fun x => x - latticeMap (1/2,1/2))

theorem centered_prob : IsProbabilityMeasure centered := by
  constructor
  have tr : Continuous (fun x : Vec => x - latticeMap (1/2,1/2)) := continuous_id.sub continuous_const
  rw [centered, Measure.map_apply tr.measurable MeasurableSet.univ,
    Set.preimage_univ,para_prob.measure_univ]

theorem centered_bounded : ∃ R : ℝ, 1 ≤ R ∧ ∀ᵐ y ∂centered, quad Strain.zero y ≤ R := by
  let p := latticeMap (1/2,1/2)
  obtain ⟨R,hR,bd⟩ := para_bounded
  refine ⟨2 * R + 2 * quad Strain.zero p, ?_, ?_⟩
  · linarith only [hR,quad_zero_nonneg p]
  have c : Continuous (quad Strain.zero) := by unfold quad; fun_prop
  have tr : Continuous (fun x : Vec => x - p) := continuous_id.sub continuous_const
  rw [centered,ae_map_iff tr.aemeasurable (measurableSet_le c.measurable measurable_const)]
  filter_upwards [bd] with x hx
  change quad Strain.zero (x - p) ≤ _
  rw [quad_zero] at hx
  rw [quad_zero,quad_zero,Prod.fst_sub,Prod.snd_sub]
  linarith only [hx, sq_nonneg (x.1+p.1), sq_nonneg (x.2+p.2)]

theorem centered_tile : Tiling centered := by
  intro g hg hd t ht p
  let q := latticeMap (1/2,1/2)
  refine (para_tile hg hd ht (q+p)).congr_fun fun i => ?_
  have tr : Continuous (fun x : Vec => x - q) := continuous_id.sub continuous_const
  have c : Continuous (fun y : Vec => gauss g t (node i + y - p)) := by
    unfold gauss quad
    fun_prop
  rw [centered,integral_map tr.aemeasurable c.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [← add_sub_assoc, sub_sub]

end Thomson.Competitor.Planar
