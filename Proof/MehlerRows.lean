module

public import MehlerChange
public import AbelSwap
public import Mehler

@[expose] public section

/-!
# Curved rows of the Abel kernel

The chord map is increasing up to π/h. The moving singular endpoint
can therefore be replaced by this fixed limit. The regularized
integral has integrand bounded by two on the smaller radial range.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

private theorem curved_limit {h y : ℝ} (hh : 0 < h) (top : y < 3/(2*h)) : h*y/2 < 3/4 := by
  linarith only [(lt_div_iff₀ (by positivity : 0 < 2*h)).mp top]

theorem curved_upper {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (top : y < 3/(2*h)) :
    psi h y ≤ π/h ∧ ∀ u ∈ Ioo (0:ℝ) (π/h), psi h y ≤ u → y ≤ xi h u := by
  have z : 0 < h*y/2 := by positivity
  have small : h*y/2 ≤ 1 := (curved_limit hh top).le.trans (by norm_num)
  have upper := arcsin_le_pi_div_two (h*y/2)
  constructor
  · exact div_le_div_of_nonneg_right (by linarith only [upper]) hh.le
  intro u hu le
  have left : arcsin (h*y/2) ∈ Icc (-(π/2)) (π/2) :=
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (arcsin_nonneg.mpr z.le),upper⟩
  have right : h*u/2 ∈ Icc (-(π/2)) (π/2) := by
    have pos := mul_pos hh hu.1
    constructor
    · linarith only [pos,pi_pos]
    · linarith only [(lt_div_iff₀ hh).mp hu.2]
  have cmp : arcsin (h*y/2) ≤ h*u/2 := by
    unfold psi at le
    linarith only [(div_le_iff₀ hh).mp le]
  have sl := monotoneOn_sin left right cmp
  rw [sin_arcsin ((by norm_num : (-1:ℝ) ≤ 0).trans z.le) small] at sl
  rw [xi,le_div_iff₀ hh]
  linarith only [sl]

private theorem curved_den_bound {z : ℝ} (hz : 0 ≤ z) (small : z < 3/4) (t : ℝ) :
    1/2 ≤ cos (arcsin (z*sin t)) := by
  have bound : |z*sin t| ≤ 3/4 := by
    rw [abs_mul,abs_of_nonneg hz]
    exact (mul_le_of_le_one_right hz (abs_sin_le_one t)).trans small.le
  rw [cos_arcsin]
  apply Real.le_sqrt_of_sq_le
  have sq : (z*sin t)^2 ≤ (3/4:ℝ)^2 := sq_le_sq.mpr (bound.trans (le_abs_self _))
  linarith only [sq]

private theorem curved_row {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (top : y < 3/(2*h)) :
    IntegrableOn (fun u => abelK y (xi h u)) (Ioo 0 (π/h)) ∧
    (∫ u in Ioo 0 (π/h), abelK y (xi h u)) ≤ π := by
  have z : 0 ≤ h*y/2 := by positivity
  have cutoff := curved_limit hh top
  have small : h*y/2 < 1 := cutoff.trans (by norm_num)
  obtain ⟨upper,out⟩ := curved_upper hh hy top
  have ext := extend_row (g := fun u => abelK y (xi h u)) upper
    (fun u hu le => abelK_zero hy.le (out u hu le))
  constructor
  · apply ext.2
    simpa only [one_div,abelK] using
      mehler_integrable hh hy small (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  · rw [ext.1]
    have eq := mehler_change hh hy small (fun _ => 1)
    simp only [one_div] at eq
    unfold abelK
    rw [eq]
    have cont : Continuous (fun t => (cos (arcsin (h*y/2*sin t)))⁻¹) :=
      (continuous_cos.comp (continuous_arcsin.comp (continuous_const.mul continuous_sin))).inv₀
        (fun t => (mehler_den_pos z small t).ne')
    have cmp := intervalIntegral.integral_mono_on (μ := volume) pi_div_two_pos.le
      (cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (2:ℝ))) (by
        intro t _
        rw [← one_div,div_le_iff₀ (mehler_den_pos z small t)]
        linarith only [curved_den_bound z cutoff t])
    refine cmp.trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact le_of_eq (by ring)

theorem curved_rows {h : ℝ} (hh : 0 < h) : RowsOK (xi h) (3/(2*h)) (π/h) π where
  cont := by unfold xi; fun_prop
  integ := fun _ hy => (curved_row hh hy.1 hy.2).1
  bound := fun _ hy => (curved_row hh hy.1 hy.2).2

end Thomson.Email
