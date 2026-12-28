module

public import CellFar
public import CellQuarter
public import CellSmear
public import CellTail
public import CellEwald
public import CellReflect

@[expose] public section

/-!
# Neutral cells and the regularized lattice sum

Each fixed cell is heat-integrable. The estimate on distant cells gives
absolute summability after integrating the absolute value in time. This
permits summation of the point, point-area, and area-area terms together
without separating divergent series.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real Filter Set MeasureTheory

structure EvenTiling (μ : Measure Vec) : Prop where
  reflect : μ.map Neg.neg = μ
  bounded : ∃ R : ℝ, 1 ≤ R ∧ ∀ᵐ y ∂μ, quad Strain.zero y ≤ R
  tile : Tiling μ

variable {μ : Measure Vec} [IsProbabilityMeasure μ] {g : Strain}

theorem EvenTiling.summable (P : EvenTiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    Summable (fun i => ∫ t in Ioi (0:ℝ), ‖heatRow μ g i t‖) := by
  obtain ⟨R,hR,s⟩ := P.bounded
  apply Summable.of_norm_bounded_eventually (site_cube_summable.mul_left (123264*R))
  filter_upwards [site_far (1024*R),eventually_cofinite_ne (0,0)] with i hi nz
  change 1024*R ≤ quad Strain.zero (node i) at hi
  have p : 0 < quad Strain.zero (node i) := by linarith only [hi,hR]
  have far : 512*R ≤ quad g (node i) := by linarith only [hi,(quad_bounds hg (node i)).1]
  have hv : 0 < quad g (node i) := by linarith only [far,hR]
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  refine le_trans ?_ (half_price (v := node i) hg (by linarith : 0 ≤ R) p)
  rw [← gauss_integral hg (half_ne p), ← integral_const_mul]
  refine integral_mono_ae (Tiling.row_integral P.tile hg hd i).1.norm
    ((gauss_integrable hg (half_ne p)).const_mul _) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  have pos : 0 < t := ht
  simp only [heatRow,latticeGaussian,ite_eq_right nz,← half_gauss,
    Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  rw [← mul_div_assoc _ (gauss g (t/4) (node i))]
  exact div_le_div_of_nonneg_right (far_heat hg hd pos hv far hR s P.reflect) (sqrt_nonneg _)


theorem EvenTiling.hasSum (P : EvenTiling μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    HasSum (fun i => term μ g (node i)) (ewald g) := by
  have h := hasSum_integral_of_summable_integral_norm
    (F := heatRow μ g) (μ := volume.restrict (Ioi 0))
    (fun i => (Tiling.row_integral P.tile hg hd i).1) (P.summable hg hd)
  have eq : (∫ t in Ioi (0:ℝ), ∑' i, heatRow μ g i t) = ewald g := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun _ ht => (Tiling.row_sum P.tile hg hd ht).tsum_eq
  rw [eq] at h
  exact h.congr_fun fun i => (Tiling.row_integral P.tile hg hd i).2.symm


theorem centered_even : EvenTiling centered :=
  ⟨centered_reflect, centered_bounded, centered_tile⟩

theorem centered_sum (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    HasSum (fun i => term centered g (node i)) (ewald g) := by
  let := centered_prob
  exact centered_even.hasSum hg hd

end Thomson.Competitor.Planar
