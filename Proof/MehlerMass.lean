module

public import HankelTransfer

@[expose] public section

/-!
# Integrability and support of the chord moment

Multiplication by the radial variable removes the possible pole of the
chord kernel. For a profile supported below chord distance 3/2 the
moment can then be evaluated on the open interval used by Mehler's formula.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

private theorem short_le_full {h : ℝ} (hh : 0 < h) : 3/(2*h) ≤ 2/h := by
  field_simp
  norm_num

theorem chord_integrable {h : ℝ} (hh : 0 < h) {f W : ℝ → ℝ}
    (cont : ContinuousOn f (Icc (-1) 1))
    (chord : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1-d^2/2) = d⁻¹ - W (d/h)/h) :
    IntegrableOn (fun y => y*W y) (Ioo 0 (3/(2*h))) := by
  have upper (y : ℝ) (hy : y ≤ 3/(2*h)) : h*y ≤ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hh).mp (hy.trans (short_le_full hh))
  have range : MapsTo (fun y => 1-(h*y)^2/2) (Icc 0 (3/(2*h))) (Icc (-1) 1) := by
    intro y hy
    apply AnalyticEnergy.chord_range (x := h*y)
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact ⟨mul_nonneg hh.le hy.1,upper y hy.2⟩
  let g := fun y : ℝ => 1 - h*y*f (1-(h*y)^2/2)
  have cg : ContinuousOn g (Icc 0 (3/(2*h))) :=
    continuousOn_const.sub (ContinuousOn.mul (by fun_prop) (cont.comp (by fun_prop) range))
  have eq : EqOn (fun y => y*W y) g (Ioo 0 (3/(2*h))) := by
    intro y hy
    have yp := hy.1
    dsimp only [g]
    rw [chord _ (mul_pos hh yp) (upper y hy.2.le),mul_div_cancel_left₀ _ hh.ne']
    field_simp
    ring
  exact (integrableOn_congr_fun eq measurableSet_Ioo).mpr
    ((cg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)

theorem moment_short {h : ℝ} (hh : 0 < h) {W : ℝ → ℝ}
    (off : ∀ y : ℝ, 3/(2*h) ≤ y → W y = 0) (j : ℕ) :
    AnalyticEnergy.transferredMoment h W j =
      ∫ y in Ioo 0 (3/(2*h)), y*W y*Legendre.L j (1-h^2*y^2/2) := by
  rw [AnalyticEnergy.transferredMoment,intervalIntegral.integral_of_le
    (show (0:ℝ) ≤ 2/h by positivity)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
  · intro y hy
    exact ⟨hy.1,hy.2.le.trans (short_le_full hh)⟩
  · intro y hy
    have le : 3/(2*h) ≤ y := le_of_not_gt fun lt => hy.2 ⟨hy.1.1,lt⟩
    simp [off y le]

end Thomson.Email
