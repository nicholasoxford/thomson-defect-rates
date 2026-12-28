module

public import CellKernel
public import TriangleTheta

@[expose] public section

/-!
# Integrable heat tails

The nonzero lattice modes have a uniform spectral gap. After any fixed
positive time rescaling, their sum still decays exponentially. A heat
average bounded by both one and its planar mass instead admits two
power majorants, one on either side of time one.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory Set

private theorem rescaled_summand {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) (i : Index) :
    Triangle.summand (c*t) i ≤ exp (c * (1-t)) * Triangle.summand c i := by
  by_cases z : i = (0,0)
  · simp [Triangle.summand,z]
  have one : 1 ≤ (2:ℝ)/√3 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hp : 1 ≤ π := by linarith only [Real.pi_gt_d2]
  have gap : 1 ≤ π * (2/√3) * Triangle.form i :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp one) (Triangle.form_one z)
  simp only [Triangle.summand, ite_eq_right z, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left gap (mul_nonneg hc.le (sub_nonneg.mpr ht))]

theorem theta_rescaled_bound {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    Triangle.theta (c*t) ≤ exp (c * (1-t)) * Triangle.theta c :=
  hasSum_le (rescaled_summand hc ht)
    (Triangle.summable (mul_pos hc (zero_lt_one.trans_le ht))).hasSum
    ((Triangle.summable hc).hasSum.mul_left _)

theorem theta_tail_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Triangle.theta (c*t) / √t) (Ioi 1) := by
  have bound := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 1).const_mul
    (Triangle.theta c * exp c)
  have meas : Measurable (fun t : ℝ => Triangle.theta (c*t) / √t) :=
    (Triangle.theta_measurable.comp (measurable_const.mul measurable_id)).div measurable_id.sqrt
  refine Integrable.mono' bound meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t ht
  change ‖Triangle.theta (c*t) / √t‖ ≤ Triangle.theta c * exp c * exp (-c*t)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Triangle.theta_nonneg _) (sqrt_nonneg _))]
  have h := (mem_Ioi.mp ht).le
  refine (div_le_self (Triangle.theta_nonneg _) (one_le_sqrt.mpr h)).trans
    ((theta_rescaled_bound hc h).trans_eq ?_)
  rw [show c*(1-t) = c + -c*t by ring, Real.exp_add]
  ring

theorem theta_quarter_integrable :
    IntegrableOn (fun t : ℝ => Triangle.theta ((1/4)*t) / √t) (Ioi 1) :=
  theta_tail_integrable (by norm_num)

theorem heat_integrable {f : ℝ → ℝ} (m : Measurable f) (lo : ∀ t > 0, 0 ≤ f t)
    (one : ∀ t > 0, f t ≤ 1) (mass : ∀ t > 0, f t ≤ 1 / t) :
    IntegrableOn (fun t => f t / √t) (Ioi 0) := by
  have meas : Measurable (fun t : ℝ => f t / √t) := m.div measurable_id.sqrt
  have small : IntegrableOn (fun t : ℝ => t ^ (-(1/2:ℝ))) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    norm_num
  have large := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) zero_lt_one
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine IntegrableOn.union (Integrable.mono' small meas.aestronglyMeasurable ?_)
    (Integrable.mono' large meas.aestronglyMeasurable ?_)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
    change ‖f t / √t‖ ≤ t ^ (-(1/2:ℝ))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (lo t ht.1) (sqrt_nonneg _)),
      Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact div_le_div_of_nonneg_right (one t ht.1) (sqrt_nonneg _)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t ht
    have p : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    change ‖f t / √t‖ ≤ t ^ (-3/2:ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (lo t p) (sqrt_nonneg _)),
      show (-3/2:ℝ) = -(1 + 1/2) by norm_num, Real.rpow_neg p.le,
      Real.rpow_add p, Real.rpow_one, ← Real.sqrt_eq_rpow, ← one_div, ← div_div]
    exact div_le_div_of_nonneg_right (mass t p) (sqrt_nonneg _)

end Thomson.Competitor.Planar

