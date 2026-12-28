module

public import RadialJet
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# From a Gaussian bound on unit circles to a real radial jet
Cauchy's inequality applies separately at every sufficiently large center.
Only the real part of the extension on the positive axis is prescribed.
-/
noncomputable section
namespace Thomson.Email
open Filter Topology Metric Real

def GaussianExtension (Φ : ℝ → ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (A c : ℝ), 0 < A ∧ 0 < c ∧
    ∀ᶠ r : ℝ in atTop, (F r).re = Φ r ∧ DiffContOnCl ℂ F (Metric.ball (r:ℂ) 1) ∧
      ∀ z ∈ Metric.sphere (r:ℂ) 1, ‖F z‖ ≤ A * Real.exp (-c*r^2)

namespace GaussianExtension

private def entry (F : ℂ → ℂ) (i : ℕ) (r : ℝ) : ℝ :=
  (iteratedDeriv i F r).re

private def realJet (F : ℂ → ℂ) : Jet4 :=
  ⟨entry F 0,entry F 1,entry F 2,entry F 3,entry F 4⟩

variable {F : ℂ → ℂ} {r A c : ℝ}

private theorem entry_deriv (analytic : AnalyticAt ℂ F (r:ℂ)) (i : ℕ) :
    HasDerivAt (entry F i) (entry F (i+1) r) r := by
  have all : AnalyticAt ℂ (iteratedDeriv i F) (r:ℂ) := by
    induction i with
    | zero => simpa using analytic
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  unfold entry
  rw [iteratedDeriv_succ]
  exact all.differentiableAt.hasDerivAt.real_of_complex

private theorem realJet_smooth (hd : DiffContOnCl ℂ F (ball (r:ℂ) 1)) :
    (realJet F).Smooth r := by
  have an := hd.differentiableOn.analyticAt (ball_mem_nhds (r:ℂ) zero_lt_one)
  exact ⟨entry_deriv an 0,entry_deriv an 1,entry_deriv an 2,entry_deriv an 3,
    (entry_deriv an 4).continuousAt⟩

/-- One cubic term of the exponential suffices for r ≥ 1. -/
private theorem gaussian_decay (hc : 0 < c) (hr : 1 ≤ r) :
    exp (-c*r^2) ≤ (6/c^3)/r^5 := by
  have rp : 0 < r := by linarith
  have ex := Real.pow_div_factorial_le_exp (c*r^2) (by positivity) 3
  norm_num [Nat.factorial] at ex
  have powers := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr (by decide : 5 ≤ 6)) (pow_nonneg hc.le 3)
  rw [neg_mul,exp_neg]
  field_simp
  linarith only [ex,powers]

private theorem realJet_bound (ha : 0 < A) (hc : 0 < c) (hr : 1 ≤ r)
    (hd : DiffContOnCl ℂ F (ball (r:ℂ) 1))
    (hb : ∀ z ∈ sphere (r:ℂ) 1, ‖F z‖ ≤ A * exp (-c*r^2)) :
    (realJet F).Bound r ((144*A/c^3)/r^5) := by
  have est (i : ℕ) (hi : i ≤ 4) : |entry F i r| ≤ (144*A/c^3)/r^5 := by
    have f : (i.factorial:ℝ) ≤ 24 := by
      exact_mod_cast (Nat.factorial_le hi).trans (by decide : Nat.factorial 4 ≤ 24)
    calc
      _ ≤ ‖iteratedDeriv i F (r:ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ i.factorial * (A * exp (-c*r^2)) / (1:ℝ)^i :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i zero_lt_one hd hb
      _ ≤ 24 * (A * ((6/c^3)/r^5)) := by
        rw [one_pow,div_one]
        exact mul_le_mul f (mul_le_mul_of_nonneg_left (gaussian_decay hc hr) ha.le)
          (by positivity) (by norm_num)
      _ = _ := by ring
  exact ⟨est 0 (by decide),est 1 (by decide),est 2 (by decide),est 3 (by decide),est 4 le_rfl⟩

theorem jet {Φ : ℝ → ℝ} (hG : GaussianExtension Φ) :
    ∃ (f : Jet4) (K : ℝ), 0 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      f.v r = Φ r ∧ f.Smooth r ∧ f.Bound r (K/r^5) := by
  obtain ⟨F,A,c,ha,hc,ev⟩ := hG
  refine ⟨realJet F,144*A/c^3,by positivity,?_⟩
  filter_upwards [ev,eventually_ge_atTop (1:ℝ)] with r h hr
  obtain ⟨match_re,hd,hb⟩ := h
  exact ⟨by simpa [realJet,entry] using match_re,realJet_smooth hd,
    realJet_bound ha hc hr hd hb⟩

end GaussianExtension
end Thomson.Email
