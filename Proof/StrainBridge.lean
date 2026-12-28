module

public import StrainProduct
public import StrainCounts

@[expose] public section

/-!
# Conditional consequences of a uniform shell comparison

Only the shell estimate, the scale law and nonnegativity of the errors
are needed for the fourth-power obstruction and lower cost. Passing to
the full budget criterion additionally requires the upper cost estimate
and the geometric count comparisons.
-/

noncomputable section
namespace StrainBridge
open Filter Topology StrainCounts

variable {X : ℕ → Type*} {h : ℕ → ℝ} {e : ∀ n, X n → Fin n → ℝ}

/-- All comparison constants may depend on M. For each M the starting
population must work simultaneously at every positive test radius up
to the indicated maximum. -/
structure UniformShell (h : ℕ → ℝ) (e : ∀ n, X n → Fin n → ℝ) : Prop where
  zero : Tendsto h atTop (𝓝 0)
  pos : ∀ᶠ n in atTop, 0 < h n
  scale : ∀ᶠ n in atTop, (h n)^2 * (n : ℝ) = 1
  nonneg : ∀ᶠ n in atTop, ∀ x i, 0 ≤ e n x i
  shell : ∀ M : ℝ, 1 ≤ M → ∃ c L w tmax : ℝ,
    0 < c ∧ 0 < L ∧ 0 < w ∧ 0 < tmax ∧
    ∀ᶠ n in atTop, ∀ x t, 0 < t → t ≤ tmax →
      (D (e n x) t : ℝ) ≤ M / h n →
      StrainProduct.Estimate (h n) t (C (e n x) t) c L w

theorem cost_control {n : ℕ} {s t : ℝ} {f : Fin n → ℝ}
    (scale : s^2 * (n : ℝ) = 1) (nonneg : ∀ i, 0 ≤ f i) (ht : 0 ≤ t) :
    0 ≤ C f t ∧ s^2 * C f t ≤ t^2 := by
  have bound : C f t ≤ (n : ℝ) * t^2 := by
    calc
      _ ≤ ∑ _i : Fin n, t^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (le_min (nonneg i) ht) (min_le_right _ _) 2
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg s)).trans_eq
    (by rw [← mul_assoc, scale, one_mul])

namespace UniformShell

/-- The two product inequalities share one constant, one tolerance cutoff
and a starting population uniform in the test tolerance and configuration. -/
theorem product (I : UniformShell h e) {M : ℝ} (hm : 1 ≤ M) :
    ∃ κ τ : ℝ, 0 < κ ∧ 0 < τ ∧
      ∀ᶠ n in atTop, ∀ x t, 0 < t → t ≤ τ → (D (e n x) t : ℝ) ≤ M / h n →
        κ ≤ h n * t^2 * C (e n x) t ∧ κ * h n ≤ t^4 := by
  obtain ⟨c, L, w, tmax, hc, hl, hw, htmax, shell⟩ := I.shell M hm
  obtain ⟨κ, δ, hk, hd, bound⟩ := StrainProduct.uniform hc hl hw
  refine ⟨κ, min tmax δ, hk, lt_min htmax hd, ?_⟩
  filter_upwards [I.pos, I.zero.eventually (ge_mem_nhds hd), I.scale,
    I.nonneg, shell] with n hn small scale nonneg cmp
  intro x t ht cap low
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp cap
  obtain ⟨sp, control⟩ := cost_control scale (nonneg x) ht.le
  exact bound _ _ _ hn small ht.le h₂ sp control (cmp x t ht h₁ low)

/-- The derived fourth-power obstruction extends to every tolerance.
For nonpositive t, testing the positive radius h rules out a small count. -/
theorem fourth (I : UniformShell h e) {M : ℝ} (hm : 1 ≤ M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, ∀ x t,
      (D (e n x) t : ℝ) ≤ M / h n → κ * h n ≤ t^4 := by
  obtain ⟨c, τ, hc, hτ, bounds⟩ := I.product hm
  refine ⟨min c (τ^4), lt_min hc (by positivity), ?_⟩
  have cube : Tendsto (fun n => (h n)^3) atTop (𝓝 0) := by simpa using I.zero.pow 3
  filter_upwards [bounds, I.pos, I.zero.eventually (ge_mem_nhds hτ),
    I.zero.eventually (ge_mem_nhds zero_lt_one),
    cube.eventually (gt_mem_nhds hc)] with n prod hn hτ' h1 h3
  intro x t low
  by_cases pos : 0 < t
  · by_cases small : t ≤ τ
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le).trans
        (prod x t pos small low).2
    · exact (mul_le_of_le_one_right (by positivity) h1).trans
        ((min_le_right _ _).trans (pow_le_pow_left₀ hτ.le (le_of_not_ge small) 4))
  · have below : (D (e n x) (h n) : ℝ) ≤ M / h n :=
      (Nat.cast_le.mpr (count_antitone _ ((le_of_not_gt pos).trans hn.le))).trans low
    have forced := (prod x _ hn hτ' below).2
    exfalso
    linarith only [forced, mul_lt_mul_of_pos_right h3 hn]

/-- Divergence is uniform over all configurations of the given size.
No cost upper bound or sign restriction on t is needed. -/
theorem uniform (I : UniformShell h e) {t : ℕ → ℝ}
    (lim : Tendsto (fun n => (t n)^4 / h n) atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x, M < h n * (D (e n x) (t n) : ℝ) := by
  obtain ⟨κ, hk, fourth⟩ := I.fourth (le_max_left 1 M)
  filter_upwards [fourth, I.pos, lim.eventually (gt_mem_nhds hk)] with n forced hn small
  intro x
  by_contra! low
  rw [mul_comm] at low
  exact ((div_lt_iff₀ hn).mp small).not_ge
    (forced x _ ((le_div_iff₀ hn).mpr (low.trans (le_max_right _ _))))

theorem grows (I : UniformShell h e) {t : ℕ → ℝ}
    (lim : Tendsto (fun n => (t n)^4 / h n) atTop (𝓝 0)) (x : ∀ n, X n) :
    Tendsto (fun n => h n * (D (e n (x n)) (t n) : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [I.uniform lim M] with n large
  exact (large (x n)).le

/-- At each fixed positive cap the normalized cost stays uniformly positive.
A large tail pays directly. A small tail pays by the product estimate. -/
theorem lower_cost (I : UniformShell h e) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x, c ≤ h n * C (e n x) δ := by
  obtain ⟨κ, τ, hk, hτ, bounds⟩ := I.product (M := 1) le_rfl
  let t := min δ τ
  have ht : 0 < t := lt_min hd hτ
  have cap : t ≤ δ := min_le_left _ _
  refine ⟨min (κ / t^2) (t^2), by positivity, ?_⟩
  filter_upwards [bounds, I.pos] with n prod hn
  intro x
  by_cases low : (D (e n x) t : ℝ) ≤ 1 / h n
  · apply (min_le_left _ _).trans
    have forced := (prod x t ht (min_le_right _ _) low).1
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    linarith only [forced, mul_le_mul_of_nonneg_left (cost_mono (e n x) ht.le cap)
      (show 0 ≤ h n * t^2 by positivity)]
  · apply (min_le_right _ _).trans
    have large := (div_lt_iff₀ hn).mp (lt_of_not_ge low)
    linarith only [mul_le_mul_of_nonneg_left (tail (e n x) ht cap) hn.le,
      mul_le_mul_of_nonneg_left large.le (sq_nonneg t)]

/-- Add the separate geometric and cost upper estimates to obtain the
hypotheses of StrainCounts.Inputs.threshold. -/
theorem inputs (I : UniformShell h e) {H : ∀ n, X n → ℝ → ℕ} {δ C₀ B : ℝ}
    (hd : 0 < δ) (hb : 0 < B)
    (budget : ∀ᶠ n in atTop, ∀ x, h n * C (e n x) δ ≤ C₀)
    (dominates : ∀ᶠ n in atTop, ∀ x η, 0 < η → η ≤ δ → D (e n x) η ≤ H n x η)
    (compare : ∀ η, 0 < η → η/B ≤ δ →
      ∀ᶠ n in atTop, ∀ x, H n x η ≤ 7 * D (e n x) (η/B)) :
    StrainCounts.Inputs h e H δ C₀ B := by
  refine ⟨hd, hb, I.pos, budget, dominates, compare, ?_⟩
  intro M hm
  obtain ⟨κ, τ, hk, hτ, bounds⟩ := I.product hm
  refine ⟨κ, τ, hk, hτ, ?_⟩
  intro t ht small
  filter_upwards [bounds] with n prod
  exact fun x low => (prod x t ht small low).1

end UniformShell
end StrainBridge
