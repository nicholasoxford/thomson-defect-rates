module

public import CompetitorHex
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The triangular lattice coefficient for ordered Coulomb energy

The omitted origin makes this theta sum equal to Θ(t) − 1. We prove
summability for every positive t and dominate its integral from one by
an explicit exponential. The coefficient is strictly larger than one.
These facts require no energy comparison or planar optimality result.
-/
noncomputable section
namespace Thomson.Triangle
open Real Set MeasureTheory
open Competitor.Planar

def theta (t : ℝ) := ∑' i : Competitor.Planar.Index, if i = (0,0) then (0:ℝ) else
  Real.exp (-Real.pi * t * (2 / Real.sqrt 3) * ((i.1:ℝ)^2 + i.1*i.2 + (i.2:ℝ)^2))

def constant : ℝ := (2 - ∫ t in Set.Ioi (1:ℝ), theta t / Real.sqrt t) / Real.sqrt Real.pi

def form (i : Index) := (i.1:ℝ)^2 + i.1*i.2 + (i.2:ℝ)^2

def summand (t : ℝ) (i : Index) :=
  if i = (0,0) then (0:ℝ) else exp (-π * t * (2/√3) * form i)

theorem theta_eq (t : ℝ) : theta t = ∑' i : Index, summand t i := rfl

/-- Squared distances in the same basis used by the neutral cell calculation. -/
theorem site_sq (i : Index) :
    let v := site (√(2/√3)) i
    v.1 ^ 2 + v.2 ^ 2 = (2/√3) * form i := by
  dsimp [site,form]
  rw [mul_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2/√3), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private theorem int_sq (m : ℤ) : (m.natAbs:ℤ) ≤ m^2 := by
  rw [← Int.natAbs_sq]
  have p : (m.natAbs:ℤ) = 0 ∨ (1:ℤ) ≤ m.natAbs := by omega
  rcases p with z | p
  · simp [z]
  · nlinarith

private theorem int_majorant (i : Index) :
    (i.1.natAbs:ℤ) + i.2.natAbs ≤ 2 * (i.1^2 + i.1*i.2 + i.2^2) := by
  nlinarith only [int_sq i.1, int_sq i.2, sq_nonneg (i.1+i.2)]

theorem form_lower (i : Index) : (i.1.natAbs:ℝ) + i.2.natAbs ≤ 2 * form i := by
  unfold form
  have h := (Int.cast_le (R := ℝ)).mpr (int_majorant i)
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h
  exact h

theorem form_one {i : Index} (hi : i ≠ (0,0)) : 1 ≤ form i := by
  have hp := int_majorant i
  have nonzero : i.1 ≠ 0 ∨ i.2 ≠ 0 := by
    by_contra! eq
    exact hi (Prod.ext eq.1 eq.2)
  have le : (1:ℤ) ≤ i.1^2 + i.1*i.2 + i.2^2 := by omega
  unfold form
  exact_mod_cast le

private theorem slope {i : Index} (hi : i ≠ (0,0)) :
    7/2 * form i ≤ π * (2/√3) * form i := by
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (form_one hi))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have b : √(3:ℝ) ≤ 7/4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  linarith only [b, Real.pi_gt_d2]

theorem summand_nonneg (t : ℝ) (i : Index) : 0 ≤ summand t i := by
  unfold summand
  split <;> positivity

private def geometric (q : ℝ) (i : Index) := q^i.1.natAbs * q^i.2.natAbs

private theorem geom_sum {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) :
    HasSum (geometric q) ((2*(1-q)⁻¹-1)^2) := by
  let f : ℤ → ℝ := fun i => q^i.natAbs
  have h : HasSum f (2*(1-q)⁻¹-1) := by
    have h1 : HasSum (fun n : ℕ => f n) (1-q)⁻¹ := by
      simpa [f] using hasSum_geometric_of_lt_one hq lt
    have h2 : HasSum (fun n : ℕ => f (-(n:ℤ))) (1-q)⁻¹ := by
      simpa [f] using hasSum_geometric_of_lt_one hq lt
    simpa [f,two_mul] using HasSum.of_nat_of_neg (f := f) h1 h2
  have hp : 0 ≤ f := fun i => pow_nonneg hq i.natAbs
  rw [sq]
  exact h.mul h (h.summable.mul_of_nonneg h.summable hp hp)

private theorem summand_le_geom {t : ℝ} (ht : 0 < t) (i : Index) :
    summand t i ≤ geometric (exp (-(7/4)*t)) i := by
  unfold summand geometric
  split
  · positivity
  · next ne =>
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (slope ne) ht.le,
      mul_le_mul_of_nonneg_left (form_lower i) ht.le]

theorem summable {t : ℝ} (ht : 0 < t) : Summable (summand t) := by
  have lt : exp (-(7/4)*t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact Summable.of_nonneg_of_le (summand_nonneg t) (summand_le_geom ht)
    (geom_sum (Real.exp_nonneg _) lt).summable

theorem theta_pos {t : ℝ} (ht : 0 < t) : 0 < theta t := by
  rw [theta_eq]
  exact (summable ht).tsum_pos (summand_nonneg t) (1,0) (by simp [summand, Real.exp_pos])

theorem theta_nonneg (t : ℝ) : 0 ≤ theta t := tsum_nonneg (summand_nonneg t)

theorem theta_measurable : Measurable theta := by
  rw [show theta = fun t => ∑' i, summand t i from rfl]
  refine Measurable.tsum (f := fun i t => summand t i) fun i => ?_
  by_cases h : i = (0,0)
  · simp [h,summand]
  · simp only [summand,ite_eq_right h]
    fun_prop

private theorem base : exp (-(7/4:ℝ)) ≤ 1/5 := by
  have p : 5 ≤ exp (7/4:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/40 + 1) (Real.add_one_le_exp _) 10
    rw [← Real.exp_nat_mul, show (↑(10:ℕ):ℝ) * (7/40) = 7/4 by norm_num] at h
    exact le_trans (by norm_num) h
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) p

private def axes : Finset Index := {(1,0), (-1,0), (0,1), (0,-1)}

private def correction (i : Index) := if i ∈ axes then (4/25:ℝ) else 0

private theorem correction_sum : HasSum correction (16/25:ℝ) := by
  have h : ∑ i ∈ axes, correction i = 16/25 := by
    rw [Finset.sum_congr (s₂ := axes) (g := fun _ => (4/25:ℝ)) rfl
      (fun i hi => by simp [correction, hi])]
    norm_num [axes,Finset.sum_const]
  rw [← h]
  exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [correction,hi]

private theorem at_one (i : Index) :
    summand 1 i ≤ geometric (1/5) i - (if i = (0,0) then 1 else 0) - correction i := by
  by_cases z : i = (0,0)
  · norm_num [z,summand,geometric,correction,axes]
  rw [ite_eq_right z,sub_zero,correction]
  split
  · next ax =>
    have small : summand 1 i ≤ (1/5:ℝ)^2 := by
      unfold summand
      rw [ite_eq_right z]
      apply le_trans _ (pow_le_pow_left₀ (Real.exp_nonneg _) base 2)
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      norm_num
      linarith only [slope z,form_one z]
    refine small.trans ?_
    simp [axes] at ax
    rcases ax with rfl | rfl | rfl | rfl <;> norm_num [geometric]
  · rw [sub_zero]
    apply (summand_le_geom zero_lt_one i).trans
    rw [mul_one]
    unfold geometric
    gcongr <;> exact base

theorem theta_one_bound : theta 1 ≤ 61/100 := by
  have h := ((geom_sum (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)).sub
    (hasSum_ite_eq ((0,0) : Index) (1:ℝ))).sub correction_sum
  exact (hasSum_le at_one (summable zero_lt_one).hasSum h).trans (by norm_num)

private theorem exp_decay {t : ℝ} (ht : 1 ≤ t) (i : Index) :
    summand t i ≤ exp (7/2 * (1-t)) * summand 1 i := by
  by_cases z : i = (0,0)
  · simp [summand,z]
  simp only [summand,ite_eq_right z,← Real.exp_add,Real.exp_le_exp]
  have hz : 7/2 ≤ π * (2/√3) * form i := by linarith only [slope z,form_one z]
  linarith only [mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr ht)]

theorem theta_decay {t : ℝ} (ht : 1 ≤ t) :
    theta t ≤ exp (7/2 * (1-t)) * (61/100) := by
  exact (hasSum_le (exp_decay ht) (summable (zero_lt_one.trans_le ht)).hasSum
    ((summable zero_lt_one).hasSum.mul_left _)).trans
      (mul_le_mul_of_nonneg_left theta_one_bound (Real.exp_nonneg _))

private def envelope (t : ℝ) := (61/100 * exp (7/2)) * exp ((-7/2)*t)

private theorem majorant {t : ℝ} (ht : 1 ≤ t) : theta t / √t ≤ envelope t := by
  refine (div_le_self (theta_nonneg t) (Real.one_le_sqrt.mpr ht)).trans
    ((theta_decay ht).trans_eq ?_)
  unfold envelope
  rw [show 7/2*(1-t) = 7/2 + (-7/2)*t by ring, Real.exp_add]
  ring

private theorem envelope_int : IntegrableOn envelope (Ioi 1) :=
  (integrableOn_exp_mul_Ioi (a := -7/2) (by norm_num) 1).const_mul _

theorem integrable : IntegrableOn (fun t : ℝ => theta t / √t) (Ioi 1) := by
  refine Integrable.mono' envelope_int
    (theta_measurable.div measurable_id.sqrt).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t ht
  change ‖theta t / √t‖ ≤ envelope t
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (theta_nonneg t) (Real.sqrt_nonneg _))]
  exact majorant (mem_Ioi.mp ht).le

theorem integral_upper : (∫ t in Ioi (1:ℝ), theta t / √t) ≤ 61/350 := by
  refine (setIntegral_mono_on integrable envelope_int measurableSet_Ioi
    (fun _ ht => majorant (mem_Ioi.mp ht).le)).trans_eq ?_
  unfold envelope
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-7:ℝ)/2 < 0),
    mul_one, show (-7:ℝ)/2 = -(7/2) by ring, Real.exp_neg]
  have := Real.exp_pos (7/2)
  field_simp
  ring

theorem integral_positive : 0 < ∫ t in Ioi (1:ℝ), theta t / √t := by
  have nn : (0 : ℝ → ℝ) ≤ fun t => theta t / √t :=
    fun _ => div_nonneg (theta_nonneg _) (Real.sqrt_nonneg _)
  apply (integral_pos_iff_support_of_nonneg nn integrable).mpr
  have covered : Ioi (1:ℝ) ⊆ Function.support (fun t => theta t / √t) := by
    intro t ht
    have p : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    exact (div_pos (theta_pos p) (Real.sqrt_pos.mpr p)).ne'
  apply lt_of_lt_of_le _ (measure_mono covered)
  rw [Measure.restrict_apply measurableSet_Ioi,inter_self,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem constant_gt_one : 1 < constant := by
  unfold constant
  rw [lt_div_iff₀ (by positivity),one_mul]
  have s : √π < 9/5 := (Real.sqrt_lt Real.pi_pos.le (by norm_num)).mpr
    (Real.pi_lt_d2.trans (by norm_num))
  linarith only [integral_upper,s]

theorem constant_pos : 0 < constant := zero_lt_one.trans constant_gt_one

theorem constant_upper : constant < 2 / √π := by
  unfold constant
  exact div_lt_div_of_pos_right (sub_lt_self _ integral_positive) (by positivity)

/-- Matching the planar input's normalization is now reduced to identifying
its convergent lattice sum with this explicit Gaussian integral. -/
theorem normalization : -Competitor.scale * constant =
    2 * (∫ t in Ioi (1:ℝ), theta t / √t) - 4 := by
  unfold Competitor.scale constant
  have := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  ring

end Thomson.Triangle
