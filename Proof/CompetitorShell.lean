module

public import HeightLaw
public import Energy
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section

/-!
# Newton's shell identity with the singular kernel on the shell

The unit sphere carries probability area. The value assigned to the diagonal
is zero, so it agrees with the convention in the ordered discrete energy.
The shell law below also proves integrability at the singularity.
-/

noncomputable section
namespace Thomson.Competitor
open MeasureTheory Real Set RoundCenter Spherical
open scoped ENNReal
local instance sphereMeas : MeasurableSpace Center := borel Center
local instance sphereBorel : BorelSpace Center := ⟨rfl⟩

def K (x y : Center) : ℝ := (dist x.val y.val)⁻¹

theorem K_symm (x y : Center) : K x y = K y x := by
  simp only [K, dist_comm]

theorem K_nonneg (x y : Center) : 0 ≤ K x y := inv_nonneg.mpr dist_nonneg

theorem K_height (x y : Center) : K x y = (√(2 - 2 * height x y))⁻¹ := by
  have d : dist x.val y.val ^ 2 = 2 - 2 * height x y := by
    rw [dist_eq_norm, norm_sub_sq_real, x.property, y.property, height]
    ring
  rw [← d, Real.sqrt_sq dist_nonneg, K]

theorem K_meas : Measurable (Function.uncurry K) := by
  change Measurable (fun p : Center × Center => (dist p.1.val p.2.val)⁻¹)
  exact ((continuous_subtype_val.comp continuous_fst).dist
    (continuous_subtype_val.comp continuous_snd)).measurable.inv

def pot (μ : Measure Center) (x : Center) : ℝ := ∫ y, K x y ∂μ

def pairing (μ ν : Measure Center) : ℝ := ∫ x, pot ν x ∂μ

theorem pot_nonneg (μ : Measure Center) (x : Center) : 0 ≤ pot μ x :=
  integral_nonneg (K_nonneg _)

theorem pairing_nonneg (μ ν : Measure Center) : 0 ≤ pairing μ ν :=
  integral_nonneg (pot_nonneg _)

private theorem shell_scalar :
    (∫ x in (-1 : ℝ)..1, (√(2 - 2 * x))⁻¹) = 2 := by
  have eq := intervalIntegral.mul_integral_comp_sub_mul (a := -1) (b := 1)
    (f := fun t : ℝ => (√t)⁻¹) 2 2
  rw [show (2:ℝ)-2*1=0 by norm_num, show (2:ℝ)-2*(-1)=4 by norm_num] at eq
  have id : (∫ t in (0:ℝ)..4, (√t)⁻¹) = ∫ t in (0:ℝ)..4, t ^ (-(1/2:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 4)] at ht
    change (√t)⁻¹ = t ^ (-(1/2:ℝ))
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1]
  rw [id, integral_rpow (.inl (by norm_num)),
    show -(1/2:ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_zero, show √(4:ℝ) = 2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at eq
  linarith only [eq]

theorem shell (z : Center) : pot round z = 1 := by
  let f := fun t : ℝ => (√(2-2*t))⁻¹
  have hm : Measurable f :=
    (continuous_const.sub (continuous_const.mul continuous_id)).sqrt.measurable.inv
  have full : slice z (-1) = univ := eq_univ_of_forall fun x => (height_bounds z x).1
  have law := map_slice z (le_refl (-1:ℝ))
  rw [full, Measure.restrict_univ] at law
  have id : K z = fun x => f (height z x) := funext (K_height z)
  rw [pot, id, ← integral_map (height_cont z).measurable.aemeasurable hm.aestronglyMeasurable,
    law, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  unfold f
  rw [shell_scalar]
  norm_num

theorem K_int (z : Center) : Integrable (K z) round := by
  by_contra bad
  exact one_ne_zero ((shell z).symm.trans (integral_undef bad))

theorem round_singleton (z : Center) : round {z} = 0 := by
  have sub : ({z} : Set Center) ⊆ closedCap z.val 1 := by
    rintro x (rfl : x = z)
    exact (height_self x).ge
  apply measure_mono_null sub
  rw [← measureReal_eq_zero_iff, closed_mass z.property (by norm_num) le_rfl]
  norm_num

/-- Area at the scale of the population. -/
def area (n : ℕ) : Measure Center := (n : ℝ≥0∞) • round

theorem area_int (z : Center) (n : ℕ) : Integrable (K z) (area n) :=
  (K_int z).smul_measure (by finiteness)

theorem area_pot (n : ℕ) (z : Center) : pot (area n) z = n := by
  rw [pot, area, integral_smul_measure, smul_eq_mul, ← pot, shell]
  simp

variable {n : ℕ} {μ ν : Measure Center}

theorem pot_bound (hν : ν ≤ area n) (z : Center) : pot ν z ≤ n := by
  calc
    _ ≤ pot (area n) z := integral_mono_measure hν
      (Filter.Eventually.of_forall (K_nonneg z)) (area_int z n)
    _ = _ := area_pot n z

theorem area_null {ι : Type} [Finite ι] (hμ : μ ≤ area n) (x : ι → Center) :
    μ (range x) = 0 := by
  rw [range_eq_iUnion]
  apply measure_iUnion_null
  intro i
  exact le_zero_iff.mp ((hμ {x i}).trans (by simp [area, round_singleton]))

theorem pot_int [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : ν ≤ area n) :
    Integrable (pot ν) μ := by
  have hm : StronglyMeasurable (pot ν) := K_meas.stronglyMeasurable.integral_prod_right'
  apply (integrable_const (n : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (pot_nonneg _ _)]
  exact pot_bound hν z

theorem pairing_swap [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : ν ≤ area n) :
    pairing μ ν = pairing ν μ := by
  have hp : Integrable (Function.uncurry K) (μ.prod ν) := by
    refine (integrable_prod_iff K_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun z => (area_int z n).mono_measure hν
    · simp only [Function.uncurry_apply_pair, Real.norm_eq_abs,
        abs_of_nonneg (K_nonneg _ _)]
      exact pot_int hν
  unfold pairing pot
  rw [integral_integral_swap hp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => K_symm _ _))

end Thomson.Competitor
