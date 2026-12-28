module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Product of a transition and the difference of adjacent primitives

The value bound at order zero is essential. A bound of order h times
the full strip width would give an extra factor of width over radius.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Real Set Finset
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem product {f g : E → ℝ} {A B r : ℝ} {x : E}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (df : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i f x‖ ≤ A/r^i)
    (dg : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i g x‖ ≤ B/r^i)
    (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => f y*g y) x‖ ≤ 2^k*(A*B/r^k) := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hk : (k:ℕ∞ω) ≤ 3)).trans ?_
  have count : (∑ i ∈ range (k+1), (k.choose i:ℝ)) = 2^k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [← count,sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have di := df i (le.trans hk)
  have dj := dg (k-i) ((Nat.sub_le _ _).trans hk)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left di (Nat.cast_nonneg _))
    dj (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans di))).trans_eq ?_
  rw [mul_assoc,div_mul_div_comm,←pow_add,Nat.add_sub_of_le le]

end Thomson.Competitor.Cylinder.Blend

