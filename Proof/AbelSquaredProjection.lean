module

public import AbelSwap
public import AbelInject

@[expose] public section

/-!
# Abel projection in squared radius

The interval below the probe radius contributes zero. Changing variables
from y to y² on the remainder gives the exact factor 1/2.
-/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set

variable {W : ℝ → ℝ} {L M x : ℝ}

theorem projection_vanish (_hL : 0 < L) (le : L ≤ x) : projection L W x = 0 := by
  unfold projection
  refine (setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0:ℝ)) ?_).trans
    (integral_zero _ _)
  intro y hy
  simp only [abelK_zero hy.1.le (hy.2.le.trans le),mul_zero]

theorem projection_shorten (_hL : 0 < L) (le : L ≤ M)
    (off : ∀ y, L ≤ y → W y = 0) (x : ℝ) : projection M W x = projection L W x := by
  exact (extend_row (g := fun y => (y * W y) * abelK y x) le
    (fun y _ hy => by rw [off y hy,mul_zero,zero_mul])).1

theorem projection_square (hx : 0 < x) (lt : x < L) :
    projection L W x = (1/2)*halfAbel (L^2) (fun s => W (√s)) (x^2) := by
  let F := fun y => (y*W y)*abelK y x
  have cut : EqOn F ((Ioo x L).indicator F) (Ioo 0 L) := by
    intro y hy
    by_cases high : x < y
    · exact (indicator_of_mem (show y ∈ Ioo x L from ⟨high,hy.2⟩) F).symm
    · rw [indicator_of_notMem (fun h : y ∈ Ioo x L => high h.1)]
      unfold F
      rw [abelK_zero hy.1.le (le_of_not_gt high),mul_zero]
  have mono : StrictMonoOn (fun y : ℝ => y^2) (Icc x L) := by
    intro y hy z _ h
    exact (sq_lt_sq₀ (hx.le.trans hy.1) ((hx.le.trans hy.1).trans h.le)).mpr h
  have image : (fun y : ℝ => y^2) '' Ioo x L = Ioo (x^2) (L^2) :=
    (continuous_id'.pow 2).continuousOn.image_Ioo_of_strictMonoOn lt.le mono
  have deriv (y : ℝ) (_ : y ∈ Ioo x L) :
      HasDerivWithinAt (fun z : ℝ => z^2) (2*y) (Ioo x L) y := by
    apply HasDerivAt.hasDerivWithinAt
    apply ((hasDerivAt_id' y).pow 2).congr_deriv
    norm_num
  change (∫ y in Ioo 0 L, F y) = _
  rw [setIntegral_congr_fun measurableSet_Ioo cut,setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo hx.le le_rfl),halfAbel,← image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo deriv
      (mono.injOn.mono Ioo_subset_Icc_self),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have pos := hx.trans hy.1
  dsimp only [F,abelK]
  rw [smul_eq_mul,abs_of_pos (by positivity : 0 < 2*y),sqrt_sq pos.le]
  ring

end Thomson.Email
