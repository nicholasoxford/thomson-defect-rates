module

public import AnalyticEnergyTransfer
public import HoleMeanCore

@[expose] public section

/-!
# Combining the transfer identity with the planar inequalities

The inputs are inequalities on the planar radial functions, the
transferred moment identity, and continuity and the diagonal estimate
for the transferred chord profile. The output has the specific cutoff,
feature dimensions, retained coefficient bound, and normalization needed
by the energy and variance lemmas.
-/
noncomputable section
namespace Thomson.AnalyticEnergy
open Real Set Legendre Spherical

variable {ι : Type} [DecidableEq ι] (M : Modes ι)
variable {n : ℕ} {x : Config n} {T c : ℝ} {f W H Φ : ℝ → ℝ}

theorem retained_limit (hn : 0 < n) (hs : h n ≤ 1/30) {j : ℕ}
    (hj : j ≤ 2*Hole.cutoff n + 1) : 2 * (((j:ℝ)+1/2)*h n) ≤ 7/2 := by
  have hp := h_pos hn
  have lim : (Hole.cutoff n:ℝ) ≤ 0.85 / h n := Nat.floor_le (by positivity)
  have hc : (j:ℝ) ≤ 2*(Hole.cutoff n:ℝ)+1 := by exact_mod_cast hj
  linarith only [hs, (le_div_iff₀ hp).mp lim, mul_le_mul_of_nonneg_right hc hp.le]

include M in
/-- H is the planar transform, Φ the original nonnegative planar deficit,
W the transferred residual and f the continuous transferred kernel. -/
theorem aligned_expansion (hx : Feasible x) (hn : 0 < n) (hs : h n ≤ 1/30)
    (hf : ContinuousOn f (Icc (-1) 1))
    (hw : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1 - d^2/2) = d⁻¹ - W (d / h n) / h n)
    (wp : ∀ r : ℝ, 0 < r → 0 ≤ W r)
    (transfer : ∀ j, transferredMoment (h n) W j = H (((j:ℝ)+1/2)*h n))
    (gap : ∀ s : ℝ, 0 < s → 2*s*Φ (2*s) ≤ 1 - s*H s)
    (nonneg : ∀ r : ℝ, 0 < r → 0 ≤ Φ r)
    (cp : 0 < c) (slack : ∀ r : ℝ, 0 < r → r ≤ 7/2 → c ≤ r * Φ r)
    (moment : H (h n / 2) ≤ T)
    (hd : f 1 ≤ (T / 2 + (1/1000000) * (h n)^2) / h n) :
    ∃ e : Kernel.Expansion x W T c (2*Hole.cutoff n + 1),
      ∀ j i k, inner ℝ (e.v j i) (e.v j k) = L (j+1) (inner ℝ (x i) (x k)) := by
  let z : Center := ⟨x ⟨0,hn⟩,hx.2 _⟩
  have hp := h_pos hn
  have eq (j : ℕ) : coeff z f j = 1 - (((j:ℝ)+1/2)*h n) * H (((j:ℝ)+1/2)*h n) := by
    rw [transferred_coefficient z hp hf hw, transfer]
  have coeff_pos (j : ℕ) : 0 ≤ coeff z f j := by
    rw [eq]
    exact (mul_nonneg (by positivity) (nonneg _ (by positivity))).trans (gap _ (by positivity))
  have ret (j : ℕ) (_ : 0 < j) (hj : j ≤ 2*Hole.cutoff n + 1) : c ≤ coeff z f j := by
    rw [eq]
    exact (slack _ (by positivity) (retained_limit hn hs hj)).trans (gap _ (by positivity))
  have floor : 1 - h n * T / 2 ≤ coeff z f 0 := by
    rw [eq,Nat.cast_zero,zero_add,show 1/2 * h n = h n/2 by ring]
    linarith only [mul_le_mul_of_nonneg_left moment hp.le]
  exact ⟨transferExpansion M hx hn hf hw wp coeff_pos cp ret floor hd,
    fun j i k => vector_dot M j ⟨x i,hx.2 i⟩ ⟨x k,hx.2 k⟩⟩


/-- Uniform retained-mode constant from the Coulomb lower bound near
zero and the quadratic planar gap (B1) on the first interval. -/
theorem uniform_slack {β a : ℝ} (hb : 0 < β) (ha : 7/2 < a)
    (pole : ∀ r : ℝ, 0 < r → 1/r - T/2 ≤ Φ r)
    (quad : ∀ r : ℝ, 0 < r → r ≤ 6.4 → β*(r-a)^2 ≤ Φ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 7/2 → c ≤ r * Φ r := by
  have d : 0 < a-7/2 := sub_pos.mpr ha
  refine ⟨min (1/2) ((1/(|T|+1)) * (β*(a-7/2)^2)), by positivity, ?_⟩
  intro r hr hr'
  by_cases near : r ≤ 1/(|T|+1)
  · apply (min_le_left _ _).trans
    have small := (le_div_iff₀ (by positivity)).mp near
    have hi := mul_le_mul_of_nonneg_left (pole _ hr) hr.le
    rw [mul_sub, mul_one_div, div_self hr.ne'] at hi
    linarith only [hi,small,mul_le_mul_of_nonneg_left (le_abs_self T) hr.le,hr]
  · apply (min_le_right _ _).trans
    have dist : (a-7/2)^2 ≤ (r-a)^2 := by
      rw [← neg_sq (r-a), neg_sub]
      exact pow_le_pow_left₀ d.le (sub_le_sub_left hr' a) 2
    have lower := (mul_le_mul_of_nonneg_left dist hb.le).trans
      (quad r hr (by linarith only [hr']))
    exact mul_le_mul (le_of_not_ge near) lower (by positivity) hr.le

/-- The compact correction offsets the truncation error without any
strict gap in the planar identity. -/
theorem corrected_gap {R B E : ℝ → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (identity : ∀ s : ℝ, 0 < s → 1 - s*R s = 2*s*Φ (2*s))
    (truncation : ∀ s : ℝ, 0 < s → H s = R s - E s - ε*B s)
    (tail : ∀ s : ℝ, 0 < s → |E s| ≤ ε / (60*(1+s^2)^2))
    (correction : ∀ s : ℝ, 0 < s → 1 / (60*(1+s^2)^2) ≤ B s) :
    ∀ s : ℝ, 0 < s → 2*s*Φ (2*s) ≤ 1 - s*H s := by
  intro s hs
  rw [← identity s hs, truncation s hs]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hi := mul_le_mul_of_nonneg_left (correction s hs) he
  rw [mul_one_div] at hi
  linarith only [hi,(abs_le.mp (tail s hs)).1]

end Thomson.AnalyticEnergy
