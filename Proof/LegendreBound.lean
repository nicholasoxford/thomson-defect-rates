module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The transformed Legendre equation on the northern hemisphere

This is the one-dimensional calculation in the proof of (6). The equation
and the bound at the equator are inputs, separately from spherical harmonics.
-/
noncomputable section
namespace Thomson.Legendre
open Real Set

def domain := Ioc (0 : ℝ) (π/2)

def Q (j x : ℝ) := (j + 1/2)^2 + (4 * sin x ^ 2)⁻¹

def Q' (x : ℝ) := -(4 * (2 * sin x * cos x)) / (4 * sin x ^ 2)^2

def ODE (j : ℝ) (Y V : ℝ → ℝ) : Prop :=
  ∀ x ∈ domain, HasDerivAt Y (V x) x ∧ HasDerivAt V (-Q j x * Y x) x

def amplitude (j : ℝ) (Y V : ℝ → ℝ) (x : ℝ) := Y x ^ 2 + V x ^ 2 / Q j x

theorem sine_pos {x : ℝ} (hx : x ∈ domain) : 0 < sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (by linarith [Real.pi_pos]))

theorem Q_pos (j : ℝ) {x : ℝ} (hx : x ∈ domain) : 0 < Q j x := by
  have hs := sine_pos hx
  unfold Q
  positivity

theorem Q_deriv (j : ℝ) {x : ℝ} (hx : x ∈ domain) : HasDerivAt (Q j) (Q' x) x := by
  have hs := sine_pos hx
  have hn : 4 * sin x ^ 2 ≠ 0 := by positivity
  have h := (((Real.hasDerivAt_sin x).pow 2).const_mul 4).inv hn
  unfold Q Q'
  simpa using (h.const_add ((j+1/2)^2))

theorem Q'_nonpos {x : ℝ} (hx : x ∈ domain) : Q' x ≤ 0 := by
  have hs := sine_pos hx
  have hc := Real.cos_nonneg_of_mem_Icc
    (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem amplitude_deriv {j : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V) {x : ℝ}
    (hx : x ∈ domain) :
    HasDerivAt (amplitude j Y V) (V x ^ 2 * (-Q' x) / Q j x ^ 2) x := by
  obtain ⟨hY, hV⟩ := h x hx
  have hq := (Q_pos j hx).ne'
  unfold amplitude
  apply ((hY.pow 2).add ((hV.pow 2).div (Q_deriv j hx) hq)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem amplitude_mono {j : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V) :
    MonotoneOn (amplitude j Y V) domain := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
  · intro x hx
    exact (amplitude_deriv h hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (amplitude_deriv h (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ domain := interior_subset hx
    rw [(amplitude_deriv h hx').deriv]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (neg_nonneg.mpr (Q'_nonpos hx'))) (sq_nonneg _)


theorem sine_lower {x : ℝ} (hx : x ∈ domain) : x ≤ 2 * sin x := by
  have hl : 1 / (2 : ℝ) ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have h := (mul_le_mul_of_nonneg_right hl hx.1.le).trans (Real.mul_le_sin hx.1.le hx.2)
  linarith

theorem Q_high {j x : ℝ} (hj : 1 ≤ j) (hx : x ∈ domain) (hhigh : 1 ≤ j*x) :
    Q j x ≤ 4*j^2 := by
  have hs := sine_pos hx
  have hj' : 0 < j := by linarith
  have hh : 1 ≤ j * (2 * sin x) :=
    hhigh.trans (mul_le_mul_of_nonneg_left (sine_lower hx) hj'.le)
  have hsq := (sq_le_sq₀ zero_le_one (by positivity : 0 ≤ j * (2 * sin x))).mpr hh
  have hi : (4 * sin x ^ 2)⁻¹ ≤ j^2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  unfold Q
  nlinarith

/-- The angular polynomial P_j(cos x) reconstructed from the transformed Y. -/
def profile (Y : ℝ → ℝ) (x : ℝ) := Y x / √(sin x)

theorem profile_derivative {j : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V)
    {x : ℝ} (hx : x ∈ domain) :
    √(sin x) * deriv (profile Y) x = V x - cos x / (2 * sin x) * Y x := by
  have hs := sine_pos hx
  have hs' := Real.sqrt_pos.mpr hs
  have hd := ((h x hx).1.div ((Real.hasDerivAt_sin x).sqrt hs.ne') hs'.ne').deriv
  change deriv (profile Y) x =
    (V x * √(sin x) - Y x * (cos x / (2 * √(sin x)))) / (√(sin x))^2 at hd
  rw [hd]
  field_simp
  rw [Real.sq_sqrt hs.le]
  ring

theorem profile_amplitude {j : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V)
    {x : ℝ} (hx : x ∈ domain) :
    sin x * deriv (profile Y) x ^ 2 ≤ 2 * Q j x * amplitude j Y V x := by
  have hs := sine_pos hx
  have hq := Q_pos j hx
  have hc : (cos x / (2 * sin x))^2 ≤ Q j x := by
    unfold Q
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    rw [div_pow, inv_eq_one_div, mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
    have hc' : cos x ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (sin x)]
    exact div_le_div_of_nonneg_right hc' (by positivity)
  have hd := congrArg (fun u : ℝ => u^2) (profile_derivative h hx)
  change (√(sin x) * deriv (profile Y) x)^2 =
    (V x - cos x / (2 * sin x) * Y x)^2 at hd
  rw [mul_pow, Real.sq_sqrt hs.le] at hd
  rw [hd]
  let u := cos x / (2 * sin x) * Y x
  have hu : u^2 ≤ Q j x * Y x ^ 2 := by
    unfold u
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  calc
    (V x - u)^2 ≤ 2 * V x ^ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg (V x + u)]
    _ ≤ 2 * V x ^ 2 + 2 * (Q j x * Y x ^ 2) := by linarith
    _ = _ := by unfold amplitude; field_simp; ring


/-- High-frequency angular derivative estimate in squared form. -/
theorem profile_high_sq {j x C : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V)
    (heq : amplitude j Y V (π/2) ≤ C / j) (hj : 1 ≤ j)
    (hx : x ∈ domain) (hhigh : 1 ≤ j*x) :
    x * deriv (profile Y) x ^ 2 ≤ 16 * C * j := by
  have hj' : 0 < j := by linarith
  have hπ : π/2 ∈ domain := ⟨by positivity, le_rfl⟩
  have hE := (amplitude_mono h hx hπ hx.2).trans heq
  have hq := Q_pos j hx
  have hE' : 0 ≤ amplitude j Y V x := by unfold amplitude; positivity
  calc
    _ ≤ 2 * sin x * deriv (profile Y) x ^ 2 :=
      mul_le_mul_of_nonneg_right (sine_lower hx) (sq_nonneg _)
    _ ≤ 4 * Q j x * amplitude j Y V x := by linarith [profile_amplitude h hx]
    _ ≤ 4 * (4*j^2) * (C/j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Q_high hj hx hhigh) (by norm_num))
        hE hE' (by positivity)
    _ = _ := by field_simp; ring

theorem profile_high {j x C : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V)
    (heq : amplitude j Y V (π/2) ≤ C / j) (hj : 1 ≤ j)
    (hx : x ∈ domain) (hhigh : 1 ≤ j*x) :
    |deriv (profile Y) x| ≤ √(16*C*j/x) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, le_div_iff₀ hx.1, mul_comm]
  exact profile_high_sq h heq hj hx hhigh

/-- The value given by the boundary expression for the cap multiplier. -/
def multiplier (j : ℝ) (Y : ℝ → ℝ) (x : ℝ) :=
  (-sin x) / (2*j*(j+1)) * deriv (profile Y) x

/-- The high-frequency decay of the cap multiplier, with a numerical constant. -/
theorem multiplier_high {j x C : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V)
    (heq : amplitude j Y V (π/2) ≤ C / j) (hj : 1 ≤ j)
    (hx : x ∈ domain) (hhigh : 1 ≤ j*x) :
    (multiplier j Y x)^2 * j^3 ≤ 4*C*x := by
  have hj' : 0 < j := by linarith
  have hfactor : 2*j*j ≤ 2*j*(j+1) := by linarith
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hfactor
  apply (mul_le_mul_iff_right₀ (show 0 < 4*j by positivity)).mp
  calc
    _ = (2*j*j)^2 * (multiplier j Y x)^2 := by ring
    _ ≤ (2*j*(j+1))^2 * (multiplier j Y x)^2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (sin x)^2 * deriv (profile Y) x ^ 2 := by
      unfold multiplier
      field_simp
    _ ≤ x^2 * deriv (profile Y) x ^ 2 :=
      mul_le_mul_of_nonneg_right Real.sin_sq_le_sq (sq_nonneg _)
    _ = x * (x * deriv (profile Y) x ^ 2) := by ring
    _ ≤ x * (16*C*j) := mul_le_mul_of_nonneg_left (profile_high_sq h heq hj hx hhigh) hx.1.le
    _ = _ := by ring

/-- Combine the high-frequency estimate with the low-frequency area bound. -/
theorem multiplier_all {j x C A : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V)
    (heq : amplitude j Y V (π/2) ≤ C / j) (hj : 1 ≤ j) (hx : x ∈ domain)
    (harea : j*x < 1 → |multiplier j Y x| ≤ A * x^2) :
    (multiplier j Y x)^2 * j^3 ≤ max (4*C) (A^2) * x := by
  rcases lt_or_ge (j*x) 1 with hlo | hhi
  · have hj' : 0 < j := by linarith
    have hx' := hx.1
    have hA := harea hlo
    have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hA)).mpr hA
    rw [sq_abs] at hsq
    have hp : (j*x)^3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity : 0 ≤ j*x) hlo.le 3
    calc
      _ ≤ (A * x^2)^2 * j^3 := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = A^2 * x * (j*x)^3 := by ring
      _ ≤ A^2 * x := mul_le_of_le_one_right (by positivity) hp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx'.le
  · exact (multiplier_high h heq hj hx hhi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.1.le)

/-- The squared H^(3/2) multiplier weight. -/
def weight (j : ℝ) := (1 + j*(j+1)) * √(1 + j*(j+1))

theorem weight_bound {j : ℝ} (hj : 1 ≤ j) : weight j ≤ 6 * j^3 := by
  have hj' : 0 < j := by linarith
  have h1 : 1 + j*(j+1) ≤ 3*j^2 := by nlinarith
  have h2 : √(1 + j*(j+1)) ≤ 2*j := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  calc
    _ ≤ 3*j^2 * (2*j) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

theorem sobolev_mode {j x C A : ℝ} {Y V : ℝ → ℝ} (h : ODE j Y V)
    (heq : amplitude j Y V (π/2) ≤ C / j) (hj : 1 ≤ j) (hx : x ∈ domain)
    (harea : j*x < 1 → |multiplier j Y x| ≤ A * x^2) :
    weight j * (multiplier j Y x)^2 ≤ 6 * max (4*C) (A^2) * x := by
  calc
    _ ≤ 6 * j^3 * (multiplier j Y x)^2 :=
      mul_le_mul_of_nonneg_right (weight_bound hj) (sq_nonneg _)
    _ = 6 * ((multiplier j Y x)^2 * j^3) := by ring
    _ ≤ 6 * (max (4*C) (A^2) * x) :=
      mul_le_mul_of_nonneg_left (multiplier_all h heq hj hx harea) (by norm_num)
    _ = _ := by ring


/-! ## Quantitative equator control from the three-term recurrence -/

/-- At the equator the ordinary Legendre recurrence relates degrees n and n+2.
The angular derivative has a minus sign from differentiating cosine. -/
structure EquatorData (Y V : ℕ → ℝ → ℝ) : Prop where
  zero : Y 0 (π/2) = 1
  one : Y 1 (π/2) = 0
  step : ∀ n : ℕ, ((n : ℝ)+2) * Y (n+2) (π/2) = -((n : ℝ)+1) * Y n (π/2)
  slope : ∀ n : ℕ, V (n+1) (π/2) = -((n : ℝ)+1) * Y n (π/2)

theorem recurrence_step {u y z : ℝ} (hu : 0 < u) (h : (u+1)*z = -u*y)
    (hy : u*y^2 ≤ 1) : (u+2)*z^2 ≤ 1 := by
  apply (mul_le_mul_iff_right₀ (show 0 < (u+1)^2 by positivity)).mp
  calc
    _ = (u+2) * ((u+1)*z)^2 := by ring
    _ = u*(u+2) * (u*y^2) := by rw [h]; ring
    _ ≤ u*(u+2) * 1 := mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ _ := by nlinarith

theorem EquatorData.value {Y V : ℕ → ℝ → ℝ} (h : EquatorData Y V) (n : ℕ) :
    ((n : ℝ)+1) * (Y n (π/2))^2 ≤ 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.zero]
  | one => simp [h.one]
  | more n ih _ =>
    have step := h.step n
    have h' := recurrence_step (z := Y (n+2) (π/2)) (u := (n : ℝ)+1)
      (y := Y n (π/2)) (by positivity) (by linarith) ih
    push_cast
    linarith

theorem EquatorData.velocity {Y V : ℕ → ℝ → ℝ} (h : EquatorData Y V)
    {n : ℕ} (hn : 0 < n) : (V n (π/2))^2 ≤ n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [h.slope]
    push_cast
    have h' := mul_le_mul_of_nonneg_left (h.value n)
      (by positivity : 0 ≤ (n : ℝ) + 1)
    linarith

/-- A constant of 2 suffices in the equatorial energy estimate. -/
theorem EquatorData.bound {Y V : ℕ → ℝ → ℝ} (h : EquatorData Y V)
    {n : ℕ} (hn : 0 < n) :
    amplitude n (Y n) (V n) (π/2) ≤ 2 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : (Y n (π/2))^2 ≤ 1 / (n : ℝ) := by
    rw [le_div_iff₀ hn']
    nlinarith [h.value n, sq_nonneg (Y n (π/2))]
  have hQ : (n : ℝ)^2 ≤ Q n (π/2) := by
    unfold Q
    apply le_add_of_le_of_nonneg _ (by positivity)
    nlinarith
  have hV : (V n (π/2))^2 / Q n (π/2) ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity : 0 < (n : ℝ)^2) hQ) hn']
    nlinarith [mul_le_mul_of_nonneg_right (h.velocity hn) hn'.le]
  unfold amplitude
  exact (add_le_add hY hV).trans (le_of_eq (by ring))

theorem EquatorData.sobolev {Y V : ℕ → ℝ → ℝ} (h : EquatorData Y V) {n : ℕ}
    (hn : 0 < n) (hode : ODE n (Y n) (V n)) {x : ℝ} (hx : x ∈ domain)
    (harea : (n : ℝ)*x < 1 → |multiplier n (Y n) x| ≤ x^2) :
    weight n * (multiplier n (Y n) x)^2 ≤ 48 * x := by
  have hj : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h' := sobolev_mode hode (h.bound hn) hj hx (A := 1) (by simpa using harea)
  norm_num at h'
  exact h'

end Thomson.Legendre
