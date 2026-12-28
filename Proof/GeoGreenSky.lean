module

public import GeoGreenLocal
public import GeoGnomonicMeasure
public import GeoWeightedKernel

@[expose] public section

/-!
# A reference linear map and the measured chord cap

The chart is injective on the entire plane. The inverse on the cap allows
the projected area comparison to be pushed forward again. The resulting
moments and pair cost use the same measure as the spherical derivative tests.
-/

noncomputable section
namespace Thomson.DyadicGeo.Gnomonic
open MeasureTheory Filter Metric Spherical RoundCenter DiskMoment SourceKernel
open scoped Topology NNReal ENNReal RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {o : Center} (F : Gnomonic o)

def screen : Point →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((innerSL ℝ F.e).prod (innerSL ℝ F.f))

theorem screen_vec (u : Point) : vec (F.screen u) = (⟪F.e,u⟫,⟪F.f,u⟫) := rfl

theorem screen_zero : F.screen o.val = 0 := by
  apply Complex.ext
  · exact F.basis.xp
  · exact F.basis.yp

theorem screen_dot {u v : Point} (hu : ⟪o.val,u⟫ = 0) :
    DiskMoment.dot (vec (F.screen u)) (vec (F.screen v)) = ⟪u,v⟫ := by
  rw [F.screen_vec,F.screen_vec]
  conv_rhs => lhs; rw [F.decomposition u]
  rw [hu,zero_smul,zero_add,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rfl

theorem screen_sky : values F.screen ∘ F.sky = Green.reference := by
  funext x
  change vec (F.screen (F.sky x).val) = _
  rw [F.screen_vec,Green.reference,← F.affine_sq,Real.sqrt_sq (norm_nonneg _)]
  have ef : ⟪F.e,F.f⟫ = 0 := (real_inner_comm _ _).trans F.basis.yx
  change (⟪F.e,‖F.affine x‖⁻¹ • F.affine x⟫, ⟪F.f,‖F.affine x‖⁻¹ • F.affine x⟫) = _
  simp only [affine,lift_apply,inner_add_right,real_inner_smul_right,F.basis.xp,
    F.basis.yp,F.basis.xx,F.basis.yy,F.basis.yx,ef,mul_zero,mul_one,zero_add,add_zero]
  rfl

theorem sky_embedding : MeasurableEmbedding F.sky :=
  F.sky_cont.measurableEmbedding (Function.LeftInverse.injective (g := F.down) F.down_sky)

variable {ℓ : ℝ}

theorem round_le_sky (hl : 0 < ℓ) (top : ℓ ≤ 1) :
    round.restrict (closedBall o (ℓ/2)) ≤ (volume.restrict (Green.interior ℓ)).map F.sky := by
  have h := Measure.map_mono (F.down_measure hl top) F.sky_cont.measurable
  have e : F.sky ∘ F.down =ᵐ[round.restrict (closedBall o (ℓ/2))] id := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    exact (F.cap_inverse hl top hp).1
  rwa [Measure.map_map F.sky_cont.measurable F.down_measurable, Measure.map_congr e,
    Measure.map_id] at h

theorem sky_comparison {Y : Development} {δ : DiskMoment.Plane → ℝ} {K : ℝ≥0} {A E : ℝ}
    (hl : 0 < ℓ) (he : 0 ≤ E) (top : ℓ ≤ 1)
    (hy : LipschitzOnWith K (values Y ∘ F.sky) (Green.interior (2*ℓ)))
    (hi : IntegrableOn δ (Green.interior (2*ℓ)))
    (hn : 0 ≤ᵐ[volume.restrict (Green.interior (2*ℓ))] δ)
    (hd : ∀ᵐ x ∂volume.restrict (Green.interior (2*ℓ)),
      1 - δ x ≤ Green.area (values Y ∘ F.sky) x)
    (hv : ∀ᵐ x ∂volume.restrict (Green.interior (2*ℓ)), ∀ v,
      DiskMoment.sq (fderiv ℝ (values Y ∘ F.sky) x v) ≤ (1 + δ x) * DiskMoment.sq v)
    (cost : (∫ x in Green.interior (2*ℓ), δ x) ≤ A * (E + ℓ^4)) :
    Moments (round.restrict (closedBall o (ℓ/2))) (fun _ => 1) (values Y) ∧
    Moments (round.restrict (closedBall o (ℓ/2))) (fun _ => 1) (values F.screen) ∧
    Green.PairCost (round.restrict (closedBall o (ℓ/2))) (values Y) (values F.screen)
      (Green.referenceConstant 1 A * (ℓ^4 * E + ℓ^8)) := by
  refine Green.chart_comparison hl he zero_le_one F.sky_embedding ?_ hy F.screen_sky hi hn hd hv cost
  simpa only [ENNReal.ofReal_one, one_smul] using F.round_le_sky hl top

/-- A bump of chord radius r fits inside the chart half-disk of radius 2r.
The corresponding loss 2⁸ in the constant is independent of the radius. -/
theorem bump_comparison {Y : Development} {r A E : ℝ} (he : 0 ≤ E) (ha : 0 ≤ A)
    (h :
      Moments (round.restrict (closedBall o ((2*r)/2))) (fun _ => 1) (values Y) ∧
      Moments (round.restrict (closedBall o ((2*r)/2))) (fun _ => 1) (values F.screen) ∧
      Green.PairCost (round.restrict (closedBall o ((2*r)/2))) (values Y) (values F.screen)
        (Green.referenceConstant 1 A * ((2*r)^4 * E + (2*r)^8))) :
    Moments (round.restrict (closedBall o r)) (fun _ => 1) (values Y) ∧
    Moments (round.restrict (closedBall o r)) (fun _ => 1) (values F.screen) ∧
    Green.PairCost (round.restrict (closedBall o r)) (values Y) (values F.screen)
      (256 * Green.referenceConstant 1 A * (r^4 * E + r^8)) := by
  rw [mul_div_cancel_left₀ r (by norm_num : (2:ℝ) ≠ 0)] at h
  refine ⟨h.1,h.2.1,h.2.2.weaken ?_⟩
  rw [mul_comm (256:ℝ) _, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Green.referenceConstant_nonneg _ ha)
  linarith only [show 0 ≤ r^4 * E by positivity]

end Thomson.DyadicGeo.Gnomonic

#print axioms Thomson.DyadicGeo.Gnomonic.sky_comparison
