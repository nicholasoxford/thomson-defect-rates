module

public import StrainGround

@[expose] public section

/-!
# Qualitative versus quantitative control of the capped cost

An error bound away from a small exceptional set gives two normalizations.
Vanishing error and a vanishing exceptional fraction suffice to bound the
cost by o(n). The square-root normalization requires stronger rates in
this argument. All statements use the actual capped six-chord errors.
-/
noncomputable section
namespace Thomson.Trade
open Filter Topology Real

/-- The exceptional labels contribute at most the square of the cap each. -/
theorem cost_le_exceptional {n : ℕ} (x : Ground n) (ε : ℝ) (E : Finset (Fin n))
    (bounds : ∀ i, i ∉ E → Cumulative.error x.val i ≤ |ε|) :
    cost n x ≤ (n:ℝ)*|ε|^2 + cap^2 * (E.card:ℝ) := by
  have nonnegative (i : Fin n) : 0 ≤ min (errors n x i) cap :=
    le_min (Cumulative.error_nonneg x.val i) (by unfold cap; norm_num)
  calc
    cost n x ≤ ∑ i : Fin n, (|ε|^2 + if i ∈ E then cap^2 else 0) := by
      unfold cost StrainCounts.C
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ E
      · rw [ite_eq_left hi]
        exact (pow_le_pow_left₀ (nonnegative i) (min_le_right _ _) 2).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      rw [ite_eq_right hi,add_zero]
      exact pow_le_pow_left₀ (nonnegative i) ((min_le_left _ _).trans (bounds i hi)) 2
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [mul_comm]

theorem cost_nonneg (n : ℕ) (x : Ground n) : 0 ≤ cost n x := by
  unfold cost StrainCounts.C
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cost_fraction {n : ℕ} (x : Ground n) (ε : ℝ) (E : Finset (Fin n))
    (bounds : ∀ i, i ∉ E → Cumulative.error x.val i ≤ |ε|) :
    cost n x / (n:ℝ) ≤ |ε|^2 + cap^2 * ((E.card:ℝ)/(n:ℝ)) := by
  by_cases hn : n = 0
  · simp [hn]; exact sq_nonneg _
  have np : 0 < (n:ℝ) := by positivity
  calc
    _ ≤ ((n:ℝ)*|ε|^2 + cap^2 * (E.card:ℝ))/(n:ℝ) :=
      div_le_div_of_nonneg_right (cost_le_exceptional x ε E bounds) np.le
    _ = _ := by field_simp

/-- Sublinear cost follows with no quantitative assumptions on either rate. -/
theorem sublinear (x : ∀ n, Ground n) (ε : ℕ → ℝ) (E : ∀ n, Finset (Fin n))
    (bounds : ∀ n i, i ∉ E n → Cumulative.error (x n).val i ≤ |ε n|)
    (eps : Tendsto ε atTop (𝓝 0))
    (exc : Tendsto (fun n => ((E n).card : ℝ) / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => cost n (x n) / (n:ℝ)) atTop (𝓝 0) := by
  have lim := (eps.abs.pow 2).add (exc.const_mul (cap^2))
  simp only [abs_zero,zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at lim
  exact squeeze_zero (fun n => div_nonneg (cost_nonneg _ _) (by positivity))
    (fun n => cost_fraction (x n) (ε n) (E n) (bounds n)) lim

/-- Exact square-root version of the same sufficient bound. -/
theorem cost_root {n : ℕ} (x : Ground n) (ε : ℝ) (E : Finset (Fin n))
    (bounds : ∀ i, i ∉ E → Cumulative.error x.val i ≤ |ε|) :
    h n * cost n x ≤ √(n:ℝ)*|ε|^2 + cap^2 * ((E.card:ℝ)/√(n:ℝ)) := by
  have hn : h n * (n:ℝ) = √(n:ℝ) := by
    by_cases eq : n = 0
    · simp [h, eq]
    have nz : √(n:ℝ) ≠ 0 := by positivity
    unfold h
    field_simp
    exact (Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)).symm
  have hp : 0 ≤ h n := by unfold h; positivity
  apply (mul_le_mul_of_nonneg_left (cost_le_exceptional x ε E bounds) hp).trans_eq
  rw [mul_add, ← mul_assoc, hn, h, div_eq_mul_inv]
  ring

/-- Explicit rate assumptions sufficient for a square-root cost budget. -/
theorem root_budget {n : ℕ} (x : Ground n) (ε : ℝ) (E : Finset (Fin n))
    (bounds : ∀ i, i ∉ E → Cumulative.error x.val i ≤ |ε|)
    {A B : ℝ} (ordinary : √(n:ℝ)*|ε|^2 ≤ A)
    (exceptional : (E.card:ℝ)/√(n:ℝ) ≤ B) :
    h n * cost n x ≤ A + cap^2 * B :=
  (cost_root x ε E bounds).trans (add_le_add ordinary
    (mul_le_mul_of_nonneg_left exceptional (sq_nonneg _)))

end Thomson.Trade
