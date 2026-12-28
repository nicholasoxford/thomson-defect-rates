module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The period of a sixth-power phase around a circle

A change of chart by a multiple of a sixth turn leaves the sixth power
of the rotation unchanged. The resulting loop can be integrated by an
integrating factor without choosing a global argument. The round frame
contributes cos θ to the angular velocity at colatitude θ.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real MeasureTheory Filter Topology

private theorem closed_phase {v : ℝ → ℝ} {u : ℝ → ℂ}
    (cv : Continuous v) (nz : u 0 ≠ 0) (loop : u (2*π) = u 0)
    (du : ∀ s, HasDerivAt u (6 * Complex.I * (v s : ℂ) * u s) s) :
    ∃ k : ℤ, (∫ s in (0:ℝ)..2*π, v s) = (k:ℝ)*(π/3) := by
  let Q := fun s => ∫ r in (0:ℝ)..s, v r
  let F := fun s => Complex.exp (-(6 * Complex.I) * (Q s : ℂ)) * u s
  have dQ (s : ℝ) : HasDerivAt Q (v s) s :=
    intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 s)
      cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have dF (s : ℝ) : HasDerivAt F 0 s := by
    have de := ((dQ s).ofReal_comp.const_mul (-(6 * Complex.I))).cexp
    exact (de.mul (du s)).congr_deriv (by ring)
  have eq : F (2*π) = F 0 := is_const_of_deriv_eq_zero
    (fun s => (dF s).differentiableAt) (fun s => (dF s).deriv) _ _
  have q0 : Q 0 = 0 := intervalIntegral.integral_same
  have h : Complex.exp (6 * Complex.I * (Q (2*π) : ℂ)) = 1 := by
    dsimp only [F] at eq
    rw [loop, q0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      neg_mul, Complex.exp_neg] at eq
    exact inv_eq_one.mp (mul_right_cancel₀ nz eq)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have result : 6 * Q (2*π) = (k:ℝ) * (2*π) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast
    linear_combination hk
  refine ⟨k, ?_⟩
  change Q (2*π) = _
  linarith only [result]

/-- A closed phase whose angular velocity is six times the full connection
gives a quantized period for the difference from the round connection. -/
theorem sixth_phase_period {θ : ℝ} {q : ℝ → ℝ} {u : ℝ → ℂ}
    (cq : Continuous q) (nz : u 0 ≠ 0) (loop : u (2*π) = u 0)
    (du : ∀ s, HasDerivAt u (6 * Complex.I * ((q s + cos θ : ℝ) : ℂ) * u s) s) :
    ∃ k : ℤ, (∫ s in (0:ℝ)..2*π, q s) = (k:ℝ)*(π/3) - 2*π*cos θ := by
  have cv : Continuous (fun s => q s + cos θ) := cq.add continuous_const
  obtain ⟨k, hk⟩ := closed_phase cv nz loop du
  rw [intervalIntegral.integral_add (cq.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hk
  exact ⟨k, eq_sub_of_add_eq hk⟩

/-- It suffices to construct a rotation only locally near each parameter.
The rotation itself need not agree between charts or at the endpoints. -/
theorem local_phase_period {θ : ℝ} {q : ℝ → ℝ} {u : ℝ → ℂ}
    (cq : Continuous q) (nz : u 0 ≠ 0) (loop : u (2*π) = u 0)
    (charts : ∀ s, ∃ v : ℝ → ℂ, u =ᶠ[𝓝 s] (fun r => v r ^ 6) ∧
      HasDerivAt v (Complex.I * ((q s + cos θ : ℝ) : ℂ) * v s) s) :
    ∃ k : ℤ, (∫ s in (0:ℝ)..2*π, q s) = (k:ℝ)*(π/3) - 2*π*cos θ := by
  refine sixth_phase_period cq nz loop fun s => ?_
  obtain ⟨v, eq, dv⟩ := charts s
  refine ((dv.fun_pow 6).congr_of_eventuallyEq eq).congr_deriv ?_
  rw [eq.eq_of_nhds]
  norm_num
  ring

end Thomson.DyadicGeo

