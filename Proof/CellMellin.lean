module

public import TriangleTheta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# The neutral Mellin integral of the triangular theta series

The zero mode of the background contributes `1/t`. When this term is
subtracted from the omitted-origin theta series, inversion preserves
the integrand including its Jacobian. Both halves then converge by
the large-parameter tail bound and the power integral from one.
-/
noncomputable section
namespace Thomson.Triangle
open Real Set MeasureTheory

private theorem inversion_image :
    (fun t : ℝ => t⁻¹) '' Ioi 1 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨inv_pos.mpr (zero_lt_one.trans hs), inv_lt_one_of_one_lt₀ hs⟩
  · intro ht
    exact ⟨t⁻¹, (one_lt_inv₀ ht.1).mpr ht.2, inv_inv t⟩

private theorem fold_inversion {F : ℝ → ℝ}
    (h : ∀ t : ℝ, 1 < t → (t ^ 2)⁻¹ * F t⁻¹ = F t)
    (hf : IntegrableOn F (Ioi 1)) :
    IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), F t) = 2 * ∫ t in Ioi (1:ℝ), F t := by
  have hd : ∀ t ∈ Ioi (1:ℝ), HasDerivWithinAt (fun s => s⁻¹) (-(t ^ 2)⁻¹) (Ioi 1) t :=
    fun _ ht => hasDerivWithinAt_inv (zero_lt_one.trans ht).ne' _
  have hi : InjOn (fun t : ℝ => t⁻¹) (Ioi 1) := inv_injective.injOn
  have eq : EqOn (fun t => |-(t ^ 2)⁻¹| • F t⁻¹) F (Ioi 1) := by
    intro t ht
    simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)), smul_eq_mul]
    exact h t ht
  have small : IntegrableOn F (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← inversion_image,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi]
    exact hf.congr_fun eq.symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine ⟨small.union hf, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi small hf,
    integral_Ioc_eq_integral_Ioo, ← inversion_image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi,
    setIntegral_congr_fun measurableSet_Ioi eq, two_mul]

/-- The modular relation here is for the theta series including its origin. -/
theorem mellin_of_modular {Θ : ℝ → ℝ}
    (hΘ : ∀ t : ℝ, 0 < t → Θ t + 1 = (Θ (1/t) + 1) / t)
    (hint : IntegrableOn (fun t : ℝ => Θ t / √t) (Ioi 1)) :
    IntegrableOn (fun t : ℝ => (Θ t - 1/t) / √t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), (Θ t - 1/t) / √t) =
        2 * (∫ t in Ioi (1:ℝ), Θ t / √t) - 4 := by
  let F := fun t : ℝ => (Θ t - 1/t) / √t
  have inv : ∀ t : ℝ, 1 < t → (t ^ 2)⁻¹ * F t⁻¹ = F t := by
    intro t ht
    have p := zero_lt_one.trans ht
    have relation := (eq_div_iff p.ne').mp (hΘ t p)
    rw [one_div] at relation
    have h : Θ t⁻¹ = (Θ t + 1) * t - 1 := by linarith only [relation]
    have hs := sqrt_pos.mpr p
    dsimp [F]
    rw [h, Real.sqrt_inv, one_div, inv_inv]
    field_simp
    rw [Real.sq_sqrt p.le]
    ring
  have eq : EqOn F (fun t => Θ t / √t - t ^ (-3/2:ℝ)) (Ioi 1) := by
    intro t ht
    have p : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    dsimp [F]
    rw [sub_div, show (-3/2:ℝ) = -(1 + 1/2) by norm_num, Real.rpow_neg p.le,
      Real.rpow_add p, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp
  have hpow := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) zero_lt_one
  have hi := (hint.sub hpow).congr_fun eq.symm measurableSet_Ioi
  obtain ⟨all, twice⟩ := fold_inversion inv hi
  refine ⟨all, twice.trans ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_sub hint hpow,
    integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) zero_lt_one, Real.one_rpow]
  ring

/-- Identification with the ordered-energy coefficient used by the planar cells. -/
theorem mellin_normalization
    (modular : ∀ t : ℝ, 0 < t → theta t + 1 = (theta (1/t) + 1) / t) :
    IntegrableOn (fun t : ℝ => (theta t - 1/t) / √t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), (theta t - 1/t) / √t) = -Competitor.scale * constant := by
  rw [normalization]
  exact mellin_of_modular modular integrable

end Thomson.Triangle

