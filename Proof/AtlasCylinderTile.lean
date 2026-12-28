module

public import AtlasCylinderArea

@[expose] public section

/-! The area formula restricted to the actual patch, away from the poles. -/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Set MeasureTheory RoundCenter DyadicGeo
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

theorem chart_unique {z : Center} {x y : ℝ × ℝ} (hx : x ∈ box) (hy : y ∈ box)
    (hp : y.2 < 1) (eq : chart z x = chart z y) : x = y := by
  have xh : x.2 ∈ Icc (-1:ℝ) 1 := Ioc_subset_Icc_self hx.2
  have yh : y.2 ∈ Icc (-1:ℝ) 1 := Ioc_subset_Icc_self hy.2
  change latitude z x.2 x.1 = latitude z y.2 y.1 at eq
  have hei : x.2 = y.2 := by
    simpa only [latitude_height z xh,latitude_height z yh] using congrArg (Spherical.height z) eq
  rw [hei] at eq
  have pos : 0 < latRadius y.2 := by
    rw [latRadius,latClamp_eq yh]
    exact sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hy.2.1)])
  have co := congrArg (fun p => (act (latitudeAxis z) p).val) eq
  simp only [latitude_coordinates] at co
  have cc : cos x.1 = cos y.1 := mul_left_cancel₀ pos.ne' (congrArg (fun p : Point => p 1) co)
  have ss : sin x.1 = sin y.1 := mul_left_cancel₀ pos.ne' (congrArg (fun p : Point => p 2) co)
  have ci : cos (x.1-y.1) = 1 := by
    rw [Real.cos_sub,cc,ss]
    linarith only [sin_sq_add_cos_sq y.1]
  have angle := (cos_eq_one_iff_of_lt_of_lt
    (by linarith only [hx.1.1,hy.1.2] : -(2*π) < x.1-y.1)
    (by linarith only [hx.1.2,hy.1.1])).mp ci
  exact Prod.ext (sub_eq_zero.mp angle) hei

theorem tile_law (n : ℕ) (z : Center) {s : Set (ℝ × ℝ)} (k : IsCompact s)
    (sub : s ⊆ box) (poles : ∀ y ∈ s, y.2 < 1) :
    (ENNReal.ofReal (radius n^2) • volume.restrict s).map (chart z) =
      (Competitor.area n).restrict (chart z '' s) := by
  have eq : chart z ⁻¹' (chart z '' s) ∩ box = s := by
    ext x
    refine ⟨?_,fun h => ⟨⟨x,h,rfl⟩,sub h⟩⟩
    rintro ⟨⟨y,hm,he⟩,hx⟩
    exact (chart_unique hx (sub hm) (poles y hm) he.symm).symm ▸ hm
  rw [← scaled_law n z,Measure.restrict_map (chart_cont z).measurable
    (k.image (chart_cont z)).measurableSet,Measure.restrict_smul,
    Measure.restrict_restrict ((chart_cont z).measurable (k.image (chart_cont z)).measurableSet),eq]

end Thomson.Competitor.Cylinder

