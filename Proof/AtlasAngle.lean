module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # The scalar angle of a chart

Measure rotation by arctan of the ratio of the two components of its
first column. A secant identity proves both comparisons with constants
uniform on the whole interval of slope ratios used by the construction.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Set

private theorem secant_lt {a b : ℝ} (lt : a < b) :
    ∃ t ∈ Ioo a b, b-a = (1+t^2)*(arctan b - arctan a) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope arctan (fun v => 1/(1+v^2)) lt
    continuous_arctan.continuousOn (fun x _ => hasDerivAt_arctan x)
  have p : 0 < b-a := sub_pos.mpr lt
  have q : 0 < 1+t^2 := by positivity
  refine ⟨t,ht,?_⟩
  field_simp at he
  linarith only [he]

private theorem secant {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∃ t : ℝ, |t| ≤ 1 ∧ |t-a| ≤ |b-a| ∧ b-a = (1+t^2)*(arctan b - arctan a) := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨t,ht,e⟩ := secant_lt h
    refine ⟨t,abs_le.mpr ⟨?_,?_⟩,?_,e⟩
    · exact (abs_le.mp ha).1.trans ht.1.le
    · exact ht.2.le.trans (abs_le.mp hb).2
    rw [abs_of_pos (sub_pos.mpr h),abs_of_pos (sub_pos.mpr ht.1)]
    linarith only [ht.2]
  · exact ⟨a,ha,by simp,by simp [h]⟩
  · obtain ⟨t,ht,e⟩ := secant_lt h
    refine ⟨t,abs_le.mpr ⟨?_,?_⟩,?_,by linarith only [e]⟩
    · exact (abs_le.mp hb).1.trans ht.1.le
    · exact ht.2.le.trans (abs_le.mp ha).2
    rw [abs_of_neg (sub_neg.mpr h),abs_of_neg (sub_neg.mpr ht.2)]
    linarith only [ht.1]

theorem from_angle {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |b-a| ≤ 2 * |arctan b-arctan a| := by
  obtain ⟨t,ht,_,e⟩ := secant ha hb
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < 1+t^2)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have u := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at u
  linarith only [u]

theorem to_angle {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(1+a^2)*(arctan b-arctan a) - (b-a)| ≤ 2 * |b-a|^2 := by
  obtain ⟨t,ht,d,e⟩ := secant ha hb
  have ang : |arctan b-arctan a| ≤ |b-a| := by
    rw [e,abs_mul,abs_of_pos (by positivity : 0 < 1+t^2)]
    exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have eq : (1+a^2)*(arctan b-arctan a) - (b-a) =
      (a+t)*(a-t)*(arctan b-arctan a) := by linarith only [e]
  have c := (abs_add_le a t).trans (add_le_add ha ht)
  rw [eq,abs_mul,abs_mul,abs_sub_comm a t,pow_two,←mul_assoc]
  norm_num at c
  gcongr

end Thomson.Competitor.Cylinder

