module

public import LegendreModes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

noncomputable section
namespace Thomson.Legendre
open Real Set

def L : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n+2, t => ((2*(n:ℝ)+3) * t * L (n+1) t - ((n:ℝ)+1) * L n t) / ((n:ℝ)+2)

theorem continuous_L (n : ℕ) : Continuous (L n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  | one => exact (continuous_id : Continuous (fun t : ℝ => t))
  | more n h k =>
    rw [show L (n+2) = fun t => ((2*(n:ℝ)+3) * t * L (n+1) t - ((n:ℝ)+1) * L n t)
      / ((n:ℝ)+2) from funext fun t => by rw [L]]
    fun_prop

theorem L_cos (n : ℕ) (x : ℝ) : L n (cos x) = P n x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [L, P, pair]
  | more n h k =>
    rw [L, k, h, ← legendre_recurrence, mul_div_cancel_left₀ _ (by positivity)]

theorem L_one (n : ℕ) : L n 1 = 1 := by
  simpa using (L_cos n 0).trans (angular n).p_zero

theorem mul_L (n : ℕ) (t : ℝ) :
    t * L (n+1) t = (((n:ℝ)+2) / (2*n+3)) * L (n+2) t +
      (((n:ℝ)+1) / (2*n+3)) * L n t := by
  rw [show L (n+2) t = ((2*(n:ℝ)+3) * t * L (n+1) t - ((n:ℝ)+1) * L n t) / ((n:ℝ)+2) by rw [L]]
  field_simp
  ring

theorem cap_height (n : ℕ) (x : ℝ) :
    cap n x = ∫ t in cos x..1, L n t / 2 := by
  have eq := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := x)
    (fun t _ => Real.hasDerivAt_cos t) Real.continuous_sin.neg.continuousOn
    ((continuous_L n).div_const 2)
  rw [Real.cos_zero] at eq
  rw [intervalIntegral.integral_symm, ← eq, ← intervalIntegral.integral_neg]
  unfold cap
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Function.comp_apply, L_cos]
  ring

theorem cap_zero (x : ℝ) : cap 0 x = (1 - cos x)/2 := by
  rw [cap_height]
  simp [L, intervalIntegral.integral_const]
  ring

theorem cap_bound (n : ℕ) {x : ℝ} (hx : x ∈ domain) :
    weight n * (cap n x)^2 ≤ 48*x := by
  by_cases hn : n = 0
  · subst n
    rw [cap_zero]
    simp only [weight, Nat.cast_zero, zero_mul, add_zero, Real.sqrt_one, one_mul]
    have h1 := Real.cos_le_one x
    have h2 := Real.neg_one_le_cos x
    have h3 := Real.cos_two_mul_eq_one_sub (x/2)
    rw [show 2 * (x/2) = x by ring] at h3
    have h4 : x ≤ 2 := by linarith [hx.2, Real.pi_le_four]
    nlinarith [hx.1, Real.sin_sq_le_sq (x := x/2)]
  exact cap_angular_sobolev (Nat.pos_of_ne_zero hn) hx

end Thomson.Legendre
