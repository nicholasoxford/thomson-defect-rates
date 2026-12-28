module

public import GeoBumpMass
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section

/-! # Uniform quantitative bounds for both spherical kernel derivatives -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open Filter Topology Metric
open scoped RealInnerProductSpace

variable {r : ℝ}

theorem scaled (hr : 0 < r) :
    bump r = (r⁻¹)^2 • (fun x : Point => bump 1 (r⁻¹ • x)) := by
  funext x
  simp only [bump,Pi.smul_apply,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),mul_pow,one_pow,div_one]
  rw [inv_pow,div_eq_inv_mul 28,div_eq_inv_mul (‖x‖^2), mul_assoc]

theorem scaled_first (hr : 0 < r) :
    fderiv ℝ (bump r) = (r⁻¹)^3 • (fun x : Point => fderiv ℝ (bump 1) (r⁻¹ • x)) := by
  rw [scaled hr]
  funext x
  rw [fderiv_const_smul_field,Pi.smul_apply,Pi.smul_apply,fderiv_comp_smul,smul_smul,←pow_succ]

theorem scaled_second (hr : 0 < r) :
    fderiv ℝ (fderiv ℝ (bump r)) =
      (r⁻¹)^4 • (fun x : Point => fderiv ℝ (fderiv ℝ (bump 1)) (r⁻¹ • x)) := by
  rw [scaled_first hr]
  funext x
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fun z : Point => fderiv ℝ (bump 1) (r⁻¹ • z)) ((r⁻¹)^3),Pi.smul_apply,Pi.smul_apply,fderiv_comp_smul,smul_smul,←pow_succ]

private theorem compact_bound {F : Type*} [NormedAddCommGroup F] {u : Point → F}
    (hu : Continuous u) (hc : HasCompactSupport u) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖u x‖ ≤ C := by
  obtain ⟨C,b⟩ := hc.isCompact.exists_bound_of_continuousOn hu.continuousOn
  have pos : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨_,pos,fun x => ?_⟩
  by_cases hx : u x = 0
  · rw [hx,norm_zero]; exact pos.le
  exact (b x (subset_tsupport _ hx)).trans (le_max_right _ _)


theorem ambient_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ x : Point,
      ‖fderiv ℝ (bump r) x‖ ≤ C/r^3 ∧
      ∀ w : Point, ‖w‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ (bump r)) x w‖ ≤ C/r^4 := by
  have k := (bump_compact zero_lt_one).fderiv ℝ
  have sk := (bump_smooth 1).fderiv_right (m := 1) (by norm_num)
  obtain ⟨A,a,ha⟩ := compact_bound sk.continuous k
  obtain ⟨B,b,hb⟩ := compact_bound (sk.continuous_fderiv one_ne_zero) (k.fderiv ℝ)
  refine ⟨A+B, by positivity,?_⟩
  intro r hr x
  constructor
  · rw [scaled_first hr,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((ha _).trans (le_add_of_nonneg_right b.le)) (by positivity)
  · intro w hw
    rw [scaled_second hr,Pi.smul_apply,smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_pow,inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (ContinuousLinearMap.le_opNorm _ w).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hw).trans
    exact (hb _).trans (le_add_of_nonneg_left a.le)

end Thomson.DyadicGeo.SourceKernel
