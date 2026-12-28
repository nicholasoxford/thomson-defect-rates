module

public import LegendreProfile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! The Legendre recurrence, angular equation and the integral on a cap. -/
noncomputable section
namespace Thomson.Legendre
open Real Set Filter Topology

def pair : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 0)
  | n+1, x =>
    let (p,v) := pair n x
    (cos x * p + sin x * v / ((n:ℝ)+1), -((n:ℝ)+1) * sin x * p + cos x * v)

def P (n : ℕ) (x : ℝ) := (pair n x).1
def V (n : ℕ) (x : ℝ) := (pair n x).2

theorem P_next (n : ℕ) (x : ℝ) :
    P (n+1) x = cos x * P n x + sin x * V n x / ((n:ℝ)+1) := by
  simp [P, V, pair]

theorem V_next (n : ℕ) (x : ℝ) :
    V (n+1) x = -((n:ℝ)+1) * sin x * P n x + cos x * V n x := by
  simp [P, V, pair]

theorem continuous_PV (n : ℕ) : Continuous (P n) ∧ Continuous (V n) := by
  induction n with
  | zero => exact ⟨show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const,
      show Continuous (fun _ : ℝ => (0:ℝ)) from continuous_const⟩
  | succ n ih =>
    rw [show P (n+1) = _ from funext (P_next n), show V (n+1) = _ from funext (V_next n)]
    obtain ⟨hp,hv⟩ := ih
    constructor <;> fun_prop

theorem angular (n : ℕ) : AngularODE (n:ℝ) (P n) (V n) := by
  induction n with
  | zero =>
    constructor
    · rfl
    · rfl
    · exact (continuous_PV 0).1.continuousOn
    · exact (continuous_PV 0).2.continuousOn
    · intro x _
      exact hasDerivAt_const x (1:ℝ)
    · intro x _
      simp only [Nat.cast_zero, zero_mul, V, pair, mul_zero, sub_zero]
      exact hasDerivAt_const x (0:ℝ)
  | succ n h =>
    constructor
    · simp [P_next, h.p_zero]
    · simp [V_next, h.v_zero]
    · exact (continuous_PV _).1.continuousOn
    · exact (continuous_PV _).2.continuousOn
    · intro x hx
      have hs := sine_pos hx
      rw [show P (n+1) = _ from funext (P_next n), V_next]
      apply (((Real.hasDerivAt_cos x).mul (h.first x hx)).add
        (((Real.hasDerivAt_sin x).mul (h.second x hx)).div_const ((n:ℝ)+1))).congr_deriv
      field_simp
      ring
    · intro x hx
      have hs := sine_pos hx
      rw [show V (n+1) = _ from funext (V_next n), P_next, Nat.cast_succ]
      apply ((((Real.hasDerivAt_sin x).const_mul (-((n:ℝ)+1))).mul (h.first x hx)).add
        ((Real.hasDerivAt_cos x).mul (h.second x hx))).congr_deriv
      field_simp
      ring

theorem equator : EquatorData P V := by
  constructor
  · rfl
  · simp [P, pair]
  · intro n
    rw [P_next, V_next, Real.sin_pi_div_two, Real.cos_pi_div_two, Nat.cast_succ]
    field_simp
    ring
  · intro n
    simp [V_next]


/-- The three-term recurrence uniquely specifies the usual Legendre polynomials. -/
theorem legendre_recurrence (n : ℕ) (x : ℝ) :
    ((n:ℝ)+2) * P (n+2) x =
    (2*(n:ℝ)+3) * cos x * P (n+1) x - ((n:ℝ)+1) * P n x := by
  rw [P_next, V_next, P_next, Nat.cast_succ]
  have tr := Real.sin_sq_add_cos_sq x
  field_simp
  linear_combination -((n:ℝ)+1)^2 * ((n:ℝ)+2) * P n x * tr

def cap (n : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..x, sin t * P n t / 2

theorem cap_eq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ domain) :
    cap n x = capValue n (V n) x := by
  have ha : (0:ℝ) < n := by exact_mod_cast hn
  have hv := (continuous_PV n).2
  have hp := (continuous_PV n).1
  have hc : Continuous (fun t => capValue n (V n) t) := by unfold capValue; fun_prop
  have hk : Continuous (fun t => sin t * P n t / 2) := by fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 x) :
      HasDerivAt (fun u => capValue n (V n) u) (sin t * P n t / 2) t := by
    have ht' : t ∈ domain := ⟨ht.1,ht.2.le.trans hx.2⟩
    unfold capValue
    apply (((angular n).flux_deriv ht').neg.div_const (2*(n:ℝ)*(n+1))).congr_deriv
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
    hc.continuousOn hd (hk.intervalIntegrable _ _)
  simpa [cap, capValue] using he

theorem cap_angular_sobolev {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ domain) :
    weight n * (cap n x)^2 ≤ 48 * x := by
  rw [cap_eq hn hx]
  exact angular_sobolev equator hn (angular n) hx

end Thomson.Legendre
