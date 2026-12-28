module

public import CellMellin
public import CellAverage
public import CellHeatTail

@[expose] public section

/-!
# The regularized heat energy of a deformed lattice

The square root weight is invariant under reciprocal time after
subtracting the uniform background and the omitted origin. Integrating
the three-orientation estimate on the high-time half now suffices.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real Set MeasureTheory

def ewald (g : Strain) :=
  ∫ t in Ioi (0:ℝ), (latticeTheta g t - 1/t) / √t

theorem ewald_zero : ewald Strain.zero = -scale * Triangle.constant := by
  rw [ewald,latticeTheta_zero]
  exact (Triangle.mellin_normalization Triangle.modular).2

theorem latticeTheta_integrable {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    IntegrableOn (fun t : ℝ => latticeTheta g t / √t) (Ioi 1) := by
  refine Integrable.mono' (theta_tail_integrable (by norm_num : (0:ℝ) < 1/2))
    ((latticeTheta_measurable g).div measurable_id.sqrt).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t ht
  change ‖latticeTheta g t / √t‖ ≤ Triangle.theta (1/2*t) / √t
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (latticeTheta_nonneg g t) (sqrt_nonneg _)),
    show (1:ℝ)/2*t = t/2 by ring]
  exact div_le_div_of_nonneg_right (latticeTheta_le hg hd (zero_lt_one.trans ht)) (sqrt_nonneg _)

theorem ewald_fold {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    ewald g = 2 * (∫ t in Ioi (1:ℝ), latticeTheta g t / √t) - 4 :=
  (Triangle.mellin_of_modular (fun _ => latticeTheta_modular hg hd)
    (latticeTheta_integrable hg hd)).2

def response := 130 * ∫ t in Ioi (1:ℝ), Triangle.theta ((1/4)*t) / √t

theorem response_nonneg : 0 ≤ response := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 130)
  exact integral_nonneg fun _ => div_nonneg (Triangle.theta_nonneg _) (sqrt_nonneg _)


theorem ewald_le {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    ewald g ≤ ewald Strain.zero + response*g.norm2 := by
  let T := fun t : ℝ => Triangle.theta ((1/4)*t) / √t
  have ht : IntegrableOn T (Ioi 1) := theta_quarter_integrable
  have avg : (∫ t in Ioi (1:ℝ), 3 * (latticeTheta g t / √t)) ≤
      ∫ t in Ioi (1:ℝ), 3 * (Triangle.theta t / √t) + (193*g.norm2) * T t := by
    apply integral_mono_ae ((latticeTheta_integrable hg hd).const_mul 3)
      ((Triangle.integrable.const_mul 3).add (ht.const_mul (193*g.norm2)))
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t h
    simp only [Pi.add_apply,T]
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,
      show (1:ℝ)/4*t = t/4 by ring]
    exact div_le_div_of_nonneg_right (latticeTheta_average hg hd (zero_lt_one.trans h))
      (sqrt_nonneg _)
  rw [integral_add (Triangle.integrable.const_mul 3) (ht.const_mul (193*g.norm2)),
    integral_const_mul,integral_const_mul,integral_const_mul] at avg
  have z : Strain.zero.norm2 ≤ 1/16 := by norm_num [Strain.zero,Strain.norm2]
  have d : Strain.zero.det = 1 := by norm_num [Strain.zero,Strain.det]
  rw [ewald_fold hg hd,ewald_fold z d,latticeTheta_zero]
  have nn : 0 ≤ ∫ t in Ioi (1:ℝ), T t :=
    integral_nonneg fun _ => div_nonneg (Triangle.theta_nonneg _) (sqrt_nonneg _)
  change _ ≤ _ + (130 * ∫ t in Ioi (1:ℝ), T t)*g.norm2
  linarith only [avg,mul_nonneg g.norm2_nonneg nn]

end Thomson.Competitor.Planar

