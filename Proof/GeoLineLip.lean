module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Propagating a pointwise Lipschitz estimate along a segment

For each base point the inequality need only hold for that point
paired with all sufficiently close neighbors. No common radius and
no differentiability across the interfaces is required.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Set Filter Topology AffineMap
open scoped NNReal

theorem lipschitz_of_radial_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace F] {S : Set E} (conv : Convex ℝ S) {f : E → F} (cont : ContinuousOn f S)
    {K : ℝ≥0} (bound : ∀ p ∈ S, ∀ᶠ q in 𝓝[S] p, dist (f p) (f q) ≤ K * dist p q) :
    LipschitzOnWith K f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  let γ : ℝ → E := lineMap p q
  have cg : Continuous γ := (lipschitzWith_lineMap p q).continuous
  have pg : MapsTo γ (Icc 0 1) S := conv.mapsTo_lineMap hp hq
  let T := {t : ℝ | dist (f p) (f (γ t)) ≤ K * t * dist p q}
  have closed : IsClosed (T ∩ Icc 0 1) := by
    rw [inter_comm]
    have ct : ContinuousOn (fun t => dist (f p) (f (γ t))) (Icc 0 1) :=
      ((continuous_const (y := f p)).dist continuous_id').comp_continuousOn (cont.comp cg.continuousOn pg)
    exact isClosed_Icc.isClosed_le ct
      ((continuous_const.mul continuous_id').mul continuous_const).continuousOn
  have start : 0 ∈ T := by simp [T,γ]
  have step : ∀ t ∈ T ∩ Ico 0 1, T ∈ 𝓝[>] t := by
    rintro t ⟨ht,lo,hi⟩
    have into : Tendsto γ (𝓝[>] t) (𝓝[S] (γ t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨cg.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hi)]
        with u hu hu'
      exact pg ⟨lo.trans (le_of_lt hu),hu'⟩
    filter_upwards [self_mem_nhdsWithin,into.eventually (bound _ (pg ⟨lo,hi.le⟩))] with u hu du
    change t < u at hu
    change dist (f p) (f (γ t)) ≤ K * t * dist p q at ht
    change dist (f p) (f (γ u)) ≤ K * u * dist p q
    have eq : dist (γ t) (γ u) = (u-t)*dist p q := by
      rw [show γ = lineMap p q from rfl,dist_lineMap_lineMap,dist_comm t u,Real.dist_eq,
        abs_of_pos (sub_pos.mpr hu)]
    rw [eq] at du
    refine (dist_triangle _ (f (γ t)) _).trans ?_
    linarith only [du,ht]
  have last := closed.Icc_subset_of_forall_mem_nhdsWithin start step
    (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  simpa [T,γ] using last

end Thomson.DyadicGeo
