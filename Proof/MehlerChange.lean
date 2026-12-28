module

public import HankelPlane
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-!
# Removing the square-root endpoint in the chordal Mehler integral

The open interval avoids the vanishing derivative at the upper
endpoint. The transformed integrand extends continuously to the
closed parameter interval whenever the input profile does.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

def xi (h u : ℝ) := 2*sin (h*u/2)/h

def psi (h x : ℝ) := 2*arcsin (h*x/2)/h

variable {h y : ℝ}

private def turn (h y t : ℝ) := 2*arcsin (h*y/2*sin t)/h
private def speed (h y t : ℝ) := y*cos t / cos (arcsin (h*y/2*sin t))

private theorem turn_eq (h y t : ℝ) : turn h y t = psi h (y*sin t) := by
  rw [turn,psi,show h*(y*sin t)/2 = h*y/2*sin t by ring]

private theorem turn_cont (h y : ℝ) : Continuous (turn h y) := by
  unfold turn
  exact (continuous_const.mul (continuous_arcsin.comp (continuous_const.mul continuous_sin))).div_const h

private theorem turn_end (h y : ℝ) : turn h y 0 = 0 ∧ turn h y (π/2) = psi h y := by
  simp [turn,psi]

private theorem turn_range (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1)
    {t : ℝ} (ht : t ∈ Icc 0 (π/2)) :
    0 ≤ h*y/2*sin t ∧ h*y/2*sin t < 1 := by
  have si := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (half_le_self pi_pos.le))
  exact ⟨mul_nonneg (by positivity) si,
    (mul_le_of_le_one_right (by positivity) (sin_le_one _)).trans_lt small⟩

private theorem turn_den_pos (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1)
    {t : ℝ} (ht : t ∈ Icc 0 (π/2)) : 0 < cos (arcsin (h*y/2*sin t)) := by
  obtain ⟨nn,lt⟩ := turn_range hh hy small ht
  exact cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le (arcsin_nonneg.mpr nn),
    arcsin_lt_pi_div_two.mpr lt⟩

private theorem turn_mono (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1) :
    StrictMonoOn (turn h y) (Icc 0 (π/2)) := by
  intro a ha b hb ab
  have mem {t : ℝ} (ht : t ∈ Icc 0 (π/2)) : h*y/2*sin t ∈ Icc (-1:ℝ) 1 := by
    obtain ⟨nn,lt⟩ := turn_range hh hy small ht
    exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans nn,lt.le⟩
  have inc : Icc 0 (π/2) ⊆ Icc (-(π/2)) (π/2) :=
    Icc_subset_Icc_left (neg_nonpos.mpr pi_div_two_pos.le)
  have sl := strictMonoOn_sin (inc ha) (inc hb) ab
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (strictMonoOn_arcsin (mem ha) (mem hb)
      (mul_lt_mul_of_pos_left sl (by positivity))) (by norm_num)) hh

private theorem turn_image (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1) :
    turn h y '' Ioo 0 (π/2) = Ioo 0 (psi h y) := by
  rw [(turn_cont h y).continuousOn.image_Ioo_of_strictMonoOn pi_div_two_pos.le
    (turn_mono hh hy small), (turn_end h y).1, (turn_end h y).2]

private theorem turn_deriv (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1)
    (t : ℝ) (ht : t ∈ Ioo 0 (π/2)) :
    HasDerivWithinAt (turn h y) (speed h y t) (Ioo 0 (π/2)) t := by
  obtain ⟨nn,lt⟩ := turn_range hh hy small (Ioo_subset_Icc_self ht)
  have pos := turn_den_pos hh hy small (Ioo_subset_Icc_self ht)
  have inv : HasDerivAt arcsin (cos (arcsin (h*y/2*sin t)))⁻¹ (h*y/2*sin t) := by
    apply HasDerivAt.of_local_left_inverse continuous_arcsin.continuousAt
      (hasDerivAt_sin _) pos.ne'
    filter_upwards [Ioo_mem_nhds ((by norm_num : (-1:ℝ) < 0).trans_le nn) lt] with v hv
    exact sin_arcsin hv.1.le hv.2.le
  have dt := (hasDerivAt_sin t).const_mul (h*y/2)
  apply HasDerivAt.hasDerivWithinAt
  apply (((inv.comp t dt).const_mul 2).div_const h).congr_deriv
  unfold speed
  field_simp

private theorem turn_cancel (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1)
    (F : ℝ → ℝ) :
    EqOn (fun t => |speed h y t| • (F (turn h y t) / √(y^2-(xi h (turn h y t))^2)))
      (fun t => F (psi h (y*sin t)) / cos (arcsin (h*y/2*sin t))) (Ioo 0 (π/2)) := by
  intro t ht
  have pos := turn_den_pos hh hy small (Ioo_subset_Icc_self ht)
  obtain ⟨nn,lt⟩ := turn_range hh hy small (Ioo_subset_Icc_self ht)
  have cp := cos_pos_of_mem_Ioo
    (show t ∈ Ioo (-(π/2)) (π/2) from ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ht.1,ht.2⟩)
  have chord : xi h (turn h y t) = y*sin t := by
    rw [xi,turn,show h * (2*arcsin (h*y/2*sin t)/h) / 2 = arcsin (h*y/2*sin t) by field_simp,
      sin_arcsin ((by norm_num : (-1:ℝ) ≤ 0).trans nn) lt.le]
    field_simp
  have root : √(y^2-(xi h (turn h y t))^2) = y*cos t := by
    rw [chord,show y^2-(y*sin t)^2 = (y*cos t)^2 by
      linear_combination -y^2 * sin_sq_add_cos_sq t, Real.sqrt_sq (by positivity)]
  dsimp only
  rw [root,turn_eq, smul_eq_mul, abs_of_pos (show 0 < speed h y t by unfold speed; positivity),
    speed]
  field_simp

theorem mehler_change (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1) (F : ℝ → ℝ) :
    (∫ u in Ioo 0 (psi h y), F u / √(y^2-(xi h u)^2)) =
      (∫ t in (0:ℝ)..(π/2), F (psi h (y*sin t)) / cos (arcsin (h*y/2*sin t))) := by
  rw [← turn_image hh hy small,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (turn_deriv hh hy small) ((turn_mono hh hy small).injOn.mono Ioo_subset_Icc_self),
    intervalIntegral.integral_of_le pi_div_two_pos.le,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo (turn_cancel hh hy small F)

theorem mehler_integrableOn (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1)
    {F : ℝ → ℝ} (hf : ContinuousOn F (Icc 0 (psi h y))) :
    IntegrableOn (fun u => F u / √(y^2-(xi h u)^2)) (Ioo 0 (psi h y)) := by
  rw [← turn_image hh hy small,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (turn_deriv hh hy small) ((turn_mono hh hy small).injOn.mono Ioo_subset_Icc_self),
    integrableOn_congr_fun (turn_cancel hh hy small F) measurableSet_Ioo]
  have maps : MapsTo (turn h y) (Icc 0 (π/2)) (Icc 0 (psi h y)) := by
    have mono := (turn_mono hh hy small).monotoneOn
    intro t ht
    constructor
    · rw [← (turn_end h y).1]
      exact mono (left_mem_Icc.mpr pi_div_two_pos.le) ht ht.1
    · rw [← (turn_end h y).2]
      exact mono ht (right_mem_Icc.mpr pi_div_two_pos.le) ht.2
  have num : ContinuousOn (fun t => F (psi h (y*sin t))) (Icc 0 (π/2)) := by
    simp_rw [← turn_eq]
    exact hf.comp (turn_cont h y).continuousOn maps
  have den : Continuous (fun t => cos (arcsin (h*y/2*sin t))) :=
    continuous_cos.comp (continuous_arcsin.comp (continuous_const.mul continuous_sin))
  have quotient := num.div den.continuousOn (fun _ ht => (turn_den_pos hh hy small ht).ne')
  exact (quotient.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem mehler_integrable (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1)
    {F : ℝ → ℝ} (hf : Continuous F) :
    IntegrableOn (fun u => F u / √(y^2-(xi h u)^2)) (Ioo 0 (psi h y)) :=
  mehler_integrableOn hh hy small hf.continuousOn

end Thomson.Email
