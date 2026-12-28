module

public import GeoPhase
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! # Velocity of a local unit complex phase -/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Topology
open scoped ComplexConjugate

theorem unit_velocity {v : ℝ → ℂ} {s : ℝ} {w : ℂ} (dv : HasDerivAt v w s)
    (unit : ∀ᶠ t in 𝓝 s, ‖v t‖ = 1) :
    w = Complex.I * (((star (v s) * w).im : ℝ) : ℂ) * v s := by
  have eq : (fun t => ‖v t‖ ^ 2) =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    filter_upwards [unit] with t ht
    rw [ht,one_pow]
  have orth := dv.norm_sq.unique ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq eq)
  rw [Complex.inner,mul_comm w] at orth
  have re : (conj (v s) * w).re = 0 := by linarith only [orth]
  have pure := Complex.re_add_im (conj (v s) * w)
  rw [re,Complex.ofReal_zero,zero_add,mul_comm _ Complex.I] at pure
  rw [Complex.star_def,pure,mul_comm (conj (v s)) w,mul_assoc,Complex.conj_mul',
    unit.self_of_nhds,Complex.ofReal_one,one_pow,mul_one]

end Thomson.DyadicGeo
