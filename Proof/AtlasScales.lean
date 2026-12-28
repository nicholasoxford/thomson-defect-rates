module

public import CompetitorRows
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-!
# Summing the two bounds for a tube

Extending the finite sum by nonnegative terms permits a split at j
for every cutoff K. The increasing part is controlled by the edge bound.
The decreasing part uses the point bound.
-/
namespace Thomson.Competitor

theorem tube_scales (j K : ℕ) :
    (∑ k ∈ Finset.range K, min ((16:ℝ)^j * (1/2:ℝ)^k) (4^j * 2^k)) ≤ 3 * 8^j := by
  let F := fun k : ℕ => min ((16:ℝ)^j * (1/2:ℝ)^k) (4^j * 2^k)
  have headSum : (∑ k ∈ Finset.range j, F k) ≤ 8^j := by
    calc
      _ ≤ ∑ k ∈ Finset.range j, (4:ℝ)^j * 2^k :=
        Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ ≤ (4:ℝ)^j * 2^j := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [geom_sum_mul (2:ℝ) j]
      _ = _ := by rw [← mul_pow]; norm_num
  have tail : (∑ k ∈ Finset.range K, F (j+k)) ≤ 2 * 8^j := by
    calc
      _ ≤ ∑ k ∈ Finset.range K, (16:ℝ)^j * (1/2)^(j+k) :=
        Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = (8:ℝ)^j * ∑ k ∈ Finset.range K, (1/2:ℝ)^k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add, ← mul_assoc, ← mul_pow, show (16:ℝ)*(1/2) = 8 by norm_num]
      _ ≤ _ := by
        rw [mul_comm (2:ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [geom_sum_mul_neg (1/2:ℝ) K, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) K]
  calc
    _ ≤ ∑ k ∈ Finset.range (j+K), F k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_add_left K j))
      intro k _ _
      exact le_min (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_range_add]
      linarith only [headSum,tail]

theorem tube_total (j K : ℕ) {C R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R) {U : ℕ → ℝ}
    (pt : ∀ k < K, U k ≤ C * R * (16^j * (1/2:ℝ)^k))
    (edge : ∀ k < K, U k ≤ C * R * (4^j * 2^k)) :
    (∑ k ∈ Finset.range K, U k) ≤ 3*C*R*8^j := by
  calc
    _ ≤ ∑ k ∈ Finset.range K, C * R * min ((16:ℝ)^j * (1/2:ℝ)^k) (4^j * 2^k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_min_of_nonneg _ _ (mul_nonneg hc hr)]
      exact le_min (pt k (Finset.mem_range.mp hk)) (edge k (Finset.mem_range.mp hk))
    _ ≤ C * R * (3 * 8^j) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (tube_scales j K) (mul_nonneg hc hr)
    _ = _ := by ring

end Thomson.Competitor
