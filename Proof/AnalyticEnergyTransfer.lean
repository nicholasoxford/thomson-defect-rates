module

public import AnalyticEnergyExpansion

@[expose] public section

/-!
# Normalization of the Abel transfer

The identity between the transferred radial moment and the planar
transform in the source is still an input. The corresponding Legendre
coefficient of the continuous profile, including the exact contribution
from the singular Coulomb part, is computed here.
-/
noncomputable section
namespace Thomson.AnalyticEnergy
open MeasureTheory Real Set Legendre RoundCenter Spherical
attribute [local instance] sphMeas sphBor

/-- A derivative recurrence for the Legendre polynomials. -/
def D : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, t => ((j:ℝ)+1)*L j t + t * D j t

theorem derivative_relation (j : ℕ) (t : ℝ) :
    t * D (j+1) t = ((j:ℝ)+1) * L (j+1) t + D j t := by
  induction j with
  | zero => simp [L,D]
  | succ j ih =>
    rw [D, Nat.cast_succ, L]
    rw [show (j:ℝ) + 1 + 1 = j + 2 by ring]
    field_simp
    have e : D (j+1) t = ((j:ℝ)+1) * L j t + t * D j t := by rw [D]
    linear_combination t * ih - e

theorem derivative_L (j : ℕ) (t : ℝ) : HasDerivAt (L j) (D j t) t := by
  induction j using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const t (1:ℝ)
  | one => simpa [L,D] using hasDerivAt_id' t
  | more j a b =>
    have eq : L (j+2) = fun t => ((2*(j:ℝ)+3)*t*L (j+1) t - ((j:ℝ)+1)*L j t)/((j:ℝ)+2) :=
      funext fun _ => by rw [L]
    rw [eq, D, Nat.cast_succ]
    apply (((((hasDerivAt_id' t).const_mul (2*(j:ℝ)+3)).mul b).sub
      (a.const_mul ((j:ℝ)+1))).div_const ((j:ℝ)+2)).congr_deriv
    field_simp
    linear_combination ((j:ℝ)+1) * derivative_relation j t

theorem at_negative_one (j : ℕ) : L (j+1) (-1) = - L j (-1) := by
  induction j with
  | zero => simp [L]
  | succ j ih =>
    rw [L, ih]
    field_simp
    ring

def chordHeight (d : ℝ) : ℝ := 1 - d^2 / 2

theorem chord_deriv (d : ℝ) : HasDerivAt chordHeight (-d) d := by
  apply (hasDerivAt_const d (1:ℝ) |>.sub (((hasDerivAt_id' d).pow 2).div_const 2)).congr_deriv
  simp

theorem coulomb_deriv (j : ℕ) (d : ℝ) :
    HasDerivAt (fun x => x * (L (j+1) (chordHeight x) + L j (chordHeight x)))
      ((2*(j:ℝ)+3)*L (j+1) (chordHeight d) - (2*(j:ℝ)+1)*L j (chordHeight d)) d := by
  apply ((hasDerivAt_id' d).mul (((derivative_L (j+1) (chordHeight d)).add
    (derivative_L j (chordHeight d))).comp d (chord_deriv d))).congr_deriv
  dsimp
  have e : D (j+1) (chordHeight d) =
      ((j:ℝ)+1)*L j (chordHeight d) + chordHeight d * D j (chordHeight d) := by rw [D]
  have r := derivative_relation j (chordHeight d)
  unfold chordHeight at *
  linear_combination 2 * r - 2 * e

/-- After substituting chord distance, the Coulomb singularity cancels
against the area element. Each Legendre coefficient is exactly one. -/
theorem coulomb_integral (j : ℕ) :
    (2*(j:ℝ)+1) * (∫ d in (0:ℝ)..2, L j (chordHeight d)) = 2 := by
  induction j with
  | zero => simp [L]
  | succ j ih =>
    have ci (k : ℕ) (a : ℝ) : Continuous (fun d => a * L k (chordHeight d)) :=
      continuous_const.mul ((continuous_L k).comp (by unfold chordHeight; fun_prop))
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 2) (fun x _ => coulomb_deriv j x)
      (((ci _ _).sub (ci _ _)).intervalIntegrable 0 2)
    rw [intervalIntegral.integral_sub ((ci _ _).intervalIntegrable _ _)
      ((ci _ _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih,
      show chordHeight 2 = -1 by norm_num [chordHeight], at_negative_one] at eq
    rw [Nat.cast_succ]
    linarith only [eq]


theorem chord_range : MapsTo chordHeight (uIcc 0 2) (Icc (-1) 1) := by
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
  intro x hx
  unfold chordHeight
  constructor <;> nlinarith [hx.1,hx.2]

theorem zonal_integral (z : Center) {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (-1) 1)) :
    (∫ x, g (height z x) ∂round) = (1/2) * ∫ d in (0:ℝ)..2, d * g (chordHeight d) := by
  have eq := map_slice z (le_refl (-1))
  have full : slice z (-1) = univ := eq_univ_iff_forall.mpr (fun x => (height_bounds z x).1)
  rw [full, Measure.restrict_univ] at eq
  have measurable : AEStronglyMeasurable g (Measure.map (height z) round) := by
    rw [eq]
    exact (hc.aestronglyMeasurable measurableSet_Icc).smul_measure _
  rw [← integral_map (height_cont z).measurable.aemeasurable measurable, eq, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have sub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 2)
    (fun x _ => chord_deriv x) continuous_id'.neg.continuousOn
    (hc.mono chord_range.image_subset)
  rw [show chordHeight 0 = 1 by norm_num [chordHeight],
    show chordHeight 2 = -1 by norm_num [chordHeight]] at sub
  rw [intervalIntegral.integral_symm 1 (-1),
    ← sub, ← intervalIntegral.integral_neg]
  simp only [Function.comp_apply,mul_neg,neg_neg,mul_comm _ (g _)]

def transferredMoment (s : ℝ) (W : ℝ → ℝ) (j : ℕ) :=
  ∫ x in (0:ℝ)..2/s, x * W x * L j (1 - s^2*x^2/2)

/-- No separate integrability assumption on W at zero is needed.
The possible endpoint singularity is removed before taking integrals. -/
theorem transferred_coefficient (z : Center) {s : ℝ} (hs : 0 < s)
    {f W : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hw : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1 - d^2/2) = d⁻¹ - W (d / s) / s)
    (j : ℕ) :
    coeff z f j = 1 - (((j:ℝ)+1/2)*s) * transferredMoment s W j := by
  let A := fun d => L j (chordHeight d)
  let B := fun d => d * (A d * f (chordHeight d))
  have ch : Continuous chordHeight := by unfold chordHeight; fun_prop
  have ac : Continuous A := (continuous_L j).comp ch
  have bc : ContinuousOn B (uIcc 0 2) :=
    continuous_id'.continuousOn.mul (ac.continuousOn.mul (hf.comp ch.continuousOn chord_range))
  have eq : transferredMoment s W j = ∫ x in (0:ℝ)..2/s, (A - B) (s*x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le (by positivity : (0:ℝ) ≤ 2/s)] at hx
    have xp : 0 < x := hx.1
    have xu : s*x ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ hs).mp hx.2
    simp only [Pi.sub_apply, A, B, chordHeight]
    rw [hw _ (mul_pos hs xp) xu, mul_div_cancel_left₀ _ hs.ne', mul_pow]
    field_simp
    ring
  rw [intervalIntegral.integral_comp_mul_left (A - B) hs.ne', smul_eq_mul, mul_zero,
    mul_div_cancel₀ _ hs.ne'] at eq
  change transferredMoment s W j = s⁻¹ * (∫ x in (0:ℝ)..2, A x - B x) at eq
  rw [intervalIntegral.integral_sub (ac.intervalIntegrable _ _) bc.intervalIntegrable] at eq
  rw [coeff, zonal_integral z (g := fun t => L j t * f t) ((continuous_L j).continuousOn.mul hf),eq]
  change (2*(j:ℝ)+1) * (1/2 * (∫ d in (0:ℝ)..2, B d)) = _
  have coul : (2*(j:ℝ)+1) * (∫ d in (0:ℝ)..2, A d) = 2 := coulomb_integral j
  rw [mul_assoc _ s, ← mul_assoc s, mul_inv_cancel₀ hs.ne', one_mul]
  linarith only [coul]

end Thomson.AnalyticEnergy
