module

public import AtlasUnitMeasure
public import AtlasCylinder

@[expose] public section

/-! # A cell has the exact area law

The local inverse can be any injective measurable parametrization on
the closed reference tile. Only its differential on the tile is used.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar MeasureTheory Real Set
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

variable {n : ℕ} {F : Vec → Vec} {D : Vec → Vec →L[ℝ] Vec}

theorem scaled_tile (hn : 0 < n) (hm : Measurable F) (inj : InjOn F tile)
    (df : ∀ x ∈ tile, HasFDerivWithinAt F (D x) tile x)
    (det : ∀ x ∈ tile, (D x).det = (radius n ^ 2)⁻¹) :
    centered.map F = ENNReal.ofReal (radius n ^ 2) • volume.restrict (F '' tile) := by
  have jac := map_withDensity_abs_det_fderiv_eq_addHaar volume
    tile_compact.measurableSet.nullMeasurableSet df inj
  have eq : (fun x => ENNReal.ofReal |(D x).det|) =ᵐ[volume.restrict tile]
      (fun _ => ENNReal.ofReal ((radius n ^ 2)⁻¹)) := by
    filter_upwards [ae_restrict_mem tile_compact.measurableSet] with x hx
    rw [det x hx,abs_of_nonneg (by positivity)]
  rw [unit_law,← jac,withDensity_congr_ae eq,withDensity_const,
    Measure.map_smul _ hm.aemeasurable,smul_smul,← ENNReal.ofReal_mul (sq_nonneg _),
    mul_inv_cancel₀ (pow_ne_zero _ (radius_pos hn).ne'),ENNReal.ofReal_one,one_smul]

theorem chart_law (hn : 0 < n) (z : Center) (hm : Measurable F) (inj : InjOn F tile)
    (df : ∀ x ∈ tile, HasFDerivWithinAt F (D x) tile x)
    (det : ∀ x ∈ tile, (D x).det = (radius n ^ 2)⁻¹)
    (sub : ∀ x ∈ tile, F x ∈ box) (top : ∀ x ∈ tile, (F x).2 < 1) :
    centered.map (chart z ∘ F) =
      (Competitor.area n).restrict ((chart z ∘ F) '' tile) := by
  have con : ContinuousOn F tile := fun x hx => (df x hx).continuousWithinAt
  have k := tile_compact.image_of_continuousOn con
  rw [← Measure.map_map (chart_cont z).measurable hm,scaled_tile hn hm inj df det,
    Set.image_comp]
  exact tile_law n z k (by rintro _ ⟨x,hx,rfl⟩; exact sub x hx)
    (by rintro _ ⟨x,hx,rfl⟩; exact top x hx)

theorem inverse_det {d : Vec →L[ℝ] Vec} {a b c : ℝ}
    (ha : 0 < a) (x : ∀ z, (d z).1 = dx a b c z / radius n)
    (y : ∀ z, (d z).2 = dy a b z / radius n) :
    d.det = (radius n^2)⁻¹ := by
  rw [det_formula,x,x,y,y,div_mul_div_comm,div_mul_div_comm,← sub_div,
    area ha,pow_two]
  norm_num

end Thomson.Competitor.Cylinder

