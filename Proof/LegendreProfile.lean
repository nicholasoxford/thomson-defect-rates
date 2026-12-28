module

public import LegendreBound

@[expose] public section

/-!
# From the normalized angular equation to the cap multiplier

The data are p(x) = P_j(cos x) and its angular derivative v. We derive
the area bound, the transformed equation and the multiplier estimate.
-/
noncomputable section
namespace Thomson.Legendre
open Real Set Filter Topology

structure AngularODE (j : ℝ) (p v : ℝ → ℝ) : Prop where
  p_zero : p 0 = 1
  v_zero : v 0 = 0
  p_cont : ContinuousOn p (Icc 0 (π/2))
  v_cont : ContinuousOn v (Icc 0 (π/2))
  first : ∀ x ∈ domain, HasDerivAt p (v x) x
  second : ∀ x ∈ domain, HasDerivAt v (-(cos x / sin x) * v x - j*(j+1)*p x) x

def polarEnergy (j : ℝ) (p v : ℝ → ℝ) (x : ℝ) :=
  p x ^ 2 + v x ^ 2 / (j*(j+1))

def capValue (j : ℝ) (v : ℝ → ℝ) (x : ℝ) := -(sin x * v x) / (2*j*(j+1))

variable {j : ℝ} {p v : ℝ → ℝ}

theorem AngularODE.energy_deriv (h : AngularODE j p v) (hj : 0 < j)
    {x : ℝ} (hx : x ∈ domain) :
    HasDerivAt (polarEnergy j p v) (-(2 * cos x * v x^2) / (sin x * (j*(j+1)))) x := by
  have hs := sine_pos hx
  unfold polarEnergy
  apply (((h.first x hx).pow 2).add (((h.second x hx).pow 2).div_const (j*(j+1)))).congr_deriv
  field_simp
  ring

theorem AngularODE.energy_antitone (h : AngularODE j p v) (hj : 0 < j) :
    AntitoneOn (polarEnergy j p v) (Icc 0 (π/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact (h.p_cont.pow 2).add ((h.v_cont.pow 2).div_const _)
  · rw [interior_Icc]
    intro x hx
    exact (h.energy_deriv hj ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have hx' : x ∈ domain := ⟨hx.1, hx.2.le⟩
    rw [(h.energy_deriv hj hx').deriv]
    have hs := sine_pos hx'
    have hc := Real.cos_nonneg_of_mem_Icc
      (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem AngularODE.abs_le_one (h : AngularODE j p v) (hj : 0 < j)
    {x : ℝ} (hx : x ∈ domain) : |p x| ≤ 1 := by
  have h0 : (0 : ℝ) ∈ Icc 0 (π/2) := ⟨le_rfl, by positivity⟩
  have hE := h.energy_antitone hj h0 ⟨hx.1.le, hx.2⟩ hx.1.le
  apply (sq_le_one_iff_abs_le_one _).mp
  have hp : p x ^ 2 ≤ polarEnergy j p v x :=
    le_add_of_nonneg_right (by positivity)
  simpa [polarEnergy, h.p_zero, h.v_zero] using hp.trans hE

theorem AngularODE.flux_deriv (h : AngularODE j p v) {x : ℝ} (hx : x ∈ domain) :
    HasDerivAt (fun y => sin y * v y) (-(j*(j+1)) * sin x * p x) x := by
  have hs := sine_pos hx
  apply ((Real.hasDerivAt_sin x).mul (h.second x hx)).congr_deriv
  field_simp
  ring

/-- This proof of the area bound needs only the one-dimensional mean value
theorem for the angular flux. It works also outside the low-frequency range. -/
theorem AngularODE.area (h : AngularODE j p v) (hj : 0 < j)
    {x : ℝ} (hx : x ∈ domain) : |capValue j v x| ≤ x^2 / 2 := by
  have hsub : Icc 0 x ⊆ Icc 0 (π/2) := Icc_subset_Icc le_rfl hx.2
  obtain ⟨y, hy, hs⟩ := exists_hasDerivAt_eq_slope (fun z => sin z * v z)
    (fun z => -(j*(j+1)) * sin z * p z) hx.1
    (Real.continuous_sin.continuousOn.mul (h.v_cont.mono hsub))
    (fun z hz => h.flux_deriv ⟨hz.1, hz.2.le.trans hx.2⟩)
  simp only [Real.sin_zero, zero_mul, sub_zero] at hs
  have hy' : y ∈ domain := ⟨hy.1, hy.2.le.trans hx.2⟩
  have hx' := hx.1
  have hval : capValue j v x = sin y * p y * x / 2 := by
    unfold capValue
    rw [← (eq_div_iff hx'.ne').mp hs]
    field_simp
  rw [hval, abs_div, abs_mul, abs_mul, abs_of_pos (sine_pos hy'),
    abs_of_pos hx', abs_of_pos (by norm_num : (0 : ℝ) < 2), sq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hx'.le
  exact (mul_le_of_le_one_right (sine_pos hy').le (h.abs_le_one hj hy')).trans
    ((Real.sin_le hy.1.le).trans hy.2.le)


def factor (x : ℝ) := √(sin x)
def factorSlope (x : ℝ) := cos x / (2*√(sin x))
def transformed (p : ℝ → ℝ) (x : ℝ) := factor x * p x
def transformedSlope (p v : ℝ → ℝ) (x : ℝ) := factorSlope x * p x + factor x * v x

theorem factor_deriv {x : ℝ} (hx : x ∈ domain) :
    HasDerivAt factor (factorSlope x) x :=
  (Real.hasDerivAt_sin x).sqrt (sine_pos hx).ne'

theorem factor_slope_deriv {x : ℝ} (hx : x ∈ domain) :
    HasDerivAt factorSlope (-Q 0 x * factor x) x := by
  have hs := sine_pos hx
  have hs' := Real.sqrt_pos.mpr hs
  apply ((Real.hasDerivAt_cos x).div ((factor_deriv hx).const_mul 2)
    (show 2 * factor x ≠ 0 by unfold factor; positivity)).congr_deriv
  unfold factorSlope factor Q
  field_simp
  ring_nf
  have h4 : √(sin x)^4 = (sin x)^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt hs.le]
  have hc : cos x ^ 2 = 1 - sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [h4, Real.sq_sqrt hs.le, hc]
  ring

theorem factor_cancel {x : ℝ} (hx : x ∈ domain) :
    2 * factorSlope x = factor x * (cos x / sin x) := by
  have hs := sine_pos hx
  unfold factor factorSlope
  field_simp
  rw [Real.sq_sqrt hs.le]

theorem AngularODE.transformed_ode (h : AngularODE j p v) :
    ODE j (transformed p) (transformedSlope p v) := by
  intro x hx
  constructor
  · exact (factor_deriv hx).mul (h.first x hx)
  · apply (((factor_slope_deriv hx).mul (h.first x hx)).add
      ((factor_deriv hx).mul (h.second x hx))).congr_deriv
    have hq : Q j x = Q 0 x + j*(j+1) := by unfold Q; ring
    change (-Q 0 x * factor x) * p x + factorSlope x * v x +
      (factorSlope x * v x + factor x * (-(cos x / sin x) * v x - j*(j+1)*p x)) =
      -Q j x * (factor x * p x)
    rw [hq]
    linarith [congrArg (fun z : ℝ => z * v x) (factor_cancel hx)]

theorem AngularODE.multiplier_eq (h : AngularODE j p v)
    {x : ℝ} (hx : x ∈ domain) : multiplier j (transformed p) x = capValue j v x := by
  have heq : profile (transformed p) =ᶠ[𝓝 x] p := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually (lt_mem_nhds (sine_pos hx))]
      with y hy
    unfold profile transformed factor
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hy).ne'
  have hd := ((h.first x hx).congr_of_eventuallyEq heq).deriv
  unfold multiplier capValue
  rw [hd]
  ring


/-- The same equatorial recurrence and slope conditions can be imposed on
the untransformed angular profiles. -/
theorem EquatorData.lift {P V : ℕ → ℝ → ℝ} (h : EquatorData P V) :
    EquatorData (fun n => transformed (P n)) (fun n => transformedSlope (P n) (V n)) := by
  constructor
  · simp [transformed, factor, h.zero]
  · simp [transformed, factor, h.one]
  · intro n
    simpa [transformed, factor] using h.step n
  · intro n
    simpa [transformed, transformedSlope, factor, factorSlope] using h.slope n

/-- Quantitative bound for every nonconstant mode. Only the ordinary angular
ODE with pole normalization and the equator identities remain as inputs. -/
theorem angular_sobolev {P V : ℕ → ℝ → ℝ} (he : EquatorData P V) {n : ℕ}
    (hn : 0 < n) (h : AngularODE n (P n) (V n)) {x : ℝ} (hx : x ∈ domain) :
    weight n * (capValue n (V n) x)^2 ≤ 48 * x := by
  rw [← h.multiplier_eq hx]
  apply he.lift.sobolev hn h.transformed_ode hx
  intro _
  rw [h.multiplier_eq hx]
  exact (h.area (by exact_mod_cast hn) hx).trans (by nlinarith [sq_nonneg x])

end Thomson.Legendre
