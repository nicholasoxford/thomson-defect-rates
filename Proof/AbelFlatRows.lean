module

public import AbelFlat
public import AbelSwap

@[expose] public section

/-!
# Flat Abel rows and the finite Hankel transform

Every positive row has mass π/2. Extending it by zero on the larger
interval allows the same Fubini argument for signed radial densities.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

private theorem flat_row {U y : ℝ} (hy : y ∈ Ioo 0 U) :
    IntegrableOn (abelK y) (Ioo 0 U) ∧ (∫ u in Ioo 0 U, abelK y u) = π/2 := by
  have ext := extend_row (g := abelK y) hy.2.le (fun _ _ h => abelK_zero hy.1.le h)
  refine ⟨ext.2 ?_,ext.1.trans ?_⟩
  · unfold abelK
    simpa only [one_div] using
      flat_integrable hy.1 (continuous_const (y := (1:ℝ)))
  · simpa [abelK] using flat_change hy.1 (fun _ => 1)

theorem flat_rows (U : ℝ) : RowsOK id U U (π/2) :=
  ⟨continuous_id,fun _ hy => (flat_row hy).1,fun _ hy => (flat_row hy).2.le⟩

private theorem cosine_row {U y : ℝ} (hy : y ∈ Ioo 0 U) (s : ℝ) :
    (∫ u in Ioo 0 U, cos (s*u) * abelK y u) = π/2 * Jzero (s*y) := by
  have ext := extend_row (g := fun u => cos (s*u) * abelK y u) hy.2.le
    (fun _ _ h => by rw [abelK_zero hy.1.le h,mul_zero])
  apply ext.1.trans
  simpa only [abelK,div_eq_mul_inv] using flat_bessel hy.1 s

theorem flat_transform {U : ℝ} (up : 0 < U) {w : ℝ → ℝ} (hi : massFinite w)
    (off : ∀ r : ℝ, U ≤ r → w r = 0) (s : ℝ) :
    (π/2) * hankel w s = ∫ u in Ioo 0 U, cos (s*u)*projection U w u := by
  have cut : (∫ r in Ioo 0 U, Jzero (s*r)*(r*w r)) = hankel w s := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← Ioi_sdiff_Ioi,
      setIntegral_sdiff measurableSet_Ioi (hi.hankel_int s) (Ioi_subset_Ioi up.le)]
    rw [setIntegral_eq_zero_of_forall_eq_zero (t := Ioi U) (f := fun r => Jzero (s*r)*(r*w r)) (fun r hr => by
      rw [off r (le_of_lt hr),mul_zero,mul_zero]),sub_zero]
    rfl
  have ig : IntegrableOn (fun r => r*w r) (Ioo 0 U) :=
    IntegrableOn.mono_set hi Ioo_subset_Ioi_self
  rw [← cut,← integral_const_mul]
  apply Eq.trans _ ((flat_rows U).swap ig s)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only [id]
  rw [cosine_row hy s]
  ring

end Thomson.Email
