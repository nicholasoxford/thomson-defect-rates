module

public import AnalyticEnergyTransfer

@[expose] public section

/-!
# Differentiating finite sums of separated variables
For polynomial functions of rotated heights, differentiation under the
area integral follows from the ordinary product rule and linearity.
-/
noncomputable section
namespace Thomson.Spherical.Zonal
open MeasureTheory Real Set Legendre RoundCenter AnalyticEnergy
attribute [local instance] sphMeas sphBor

inductive Sep : (ℝ → Center → ℝ) → Prop
  | term (u : ℝ → ℝ) (v : Center → ℝ) (hu : DifferentiableAt ℝ u 0)
      (hv : Continuous v) : Sep (fun t x => u t * v x)
  | add {f g} (hf : Sep f) (hg : Sep g) : Sep (fun t x => f t x + g t x)

namespace Sep
variable {f g : ℝ → Center → ℝ}

theorem cont (hf : Sep f) (t : ℝ) : Continuous (f t) := by
  induction hf with
  | term u v _ hv => exact continuous_const.mul hv
  | add _ _ h k => exact h.add k

theorem const (c : ℝ) : Sep (fun _ _ => c) := by
  simpa using term (fun _ => c) (fun _ => 1) (differentiableAt_const _) continuous_const

theorem fixed (v : Center → ℝ) (h : Continuous v) : Sep (fun _ x => v x) := by
  simpa using term (fun _ => 1) v (differentiableAt_const _) h

theorem mul (hf : Sep f) (hg : Sep g) : Sep (fun t x => f t x * g t x) := by
  induction hf with
  | term u v hu hv =>
    induction hg with
    | term a b ha hb =>
      have h := term (fun t => u t * a t) (fun x => v x * b x) (hu.mul ha) (hv.mul hb)
      convert h using 1
      funext t x
      ring
    | add _ _ h k =>
      simp only [mul_add]
      exact h.add k
  | add _ _ h k =>
    simp only [add_mul]
    exact h.add k

theorem sub (hf : Sep f) (hg : Sep g) : Sep (fun t x => f t x - g t x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem leg (hf : Sep f) (j : ℕ) : Sep (fun t x => L j (f t x)) := by
  induction j using Nat.twoStepInduction with
  | zero => exact const 1
  | one => exact hf
  | more j a b =>
    simp only [L,div_eq_mul_inv]
    exact ((((const _).mul hf).mul b).sub ((const _).mul a)).mul (const _)

theorem legD (hf : Sep f) (j : ℕ) : Sep (fun t x => D j (f t x)) := by
  induction j with
  | zero => exact const 0
  | succ j ih =>
    simp only [D]
    exact ((const _).mul (hf.leg j)).add (hf.mul ih)

private theorem derivative (hf : Sep f) :
    ∃ v : Center → ℝ, Continuous v ∧ (∀ x, HasDerivAt (fun t => f t x) (v x) 0) ∧
      HasDerivAt (fun t => ∫ x, f t x ∂round) (∫ x, v x ∂round) 0 := by
  induction hf with
  | term u v hu hv =>
    refine ⟨fun x => deriv u 0 * v x,continuous_const.mul hv,
      fun x => hu.hasDerivAt.mul_const (v x),?_⟩
    simp_rw [integral_const_mul]
    exact hu.hasDerivAt.mul_const _
  | @add f g hf hg ih ik =>
    obtain ⟨u,cu,du,hu⟩ := ih
    obtain ⟨v,cv,dv,hv⟩ := ik
    refine ⟨fun x => u x+v x,cu.add cv,fun x => (du x).add (dv x),?_⟩
    have h (t : ℝ) : (∫ x, f t x + g t x ∂round) =
        (∫ x, f t x ∂round) + ∫ x, g t x ∂round :=
      integral_add (integrable (hf.cont t)) (integrable (hg.cont t))
    simp_rw [h,integral_add (integrable cu) (integrable cv)]
    exact hu.add hv

theorem stationary (hf : Sep f) {v : Center → ℝ}
    (d : ∀ x, HasDerivAt (fun t => f t x) (v x) 0)
    (inv : ∀ t, (∫ x, f t x ∂round) = ∫ x, f 0 x ∂round) :
    (∫ x, v x ∂round) = 0 := by
  obtain ⟨u,_,du,hu⟩ := hf.derivative
  have e : v = u := funext fun x => (d x).unique (du x)
  rw [e]
  have h : (fun t => ∫ x, f t x ∂round) = fun _ => ∫ x, f 0 x ∂round := funext inv
  rw [h] at hu
  exact hu.unique (hasDerivAt_const 0 _)

end Sep

def DD : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, t => ((j:ℝ)+2)*D j t + t * DD j t

theorem derivative_D (j : ℕ) (t : ℝ) : HasDerivAt (D j) (DD j t) t := by
  induction j with
  | zero => exact hasDerivAt_const _ _
  | succ j ih =>
    have h : D (j+1) = fun u => ((j:ℝ)+1)*L j u + u * D j u := funext fun _ => by rw [D]
    rw [h, DD]
    apply (((derivative_L j t).const_mul _).add ((hasDerivAt_id' t).mul ih)).congr_deriv
    ring

theorem continuous_D (j : ℕ) : Continuous (D j) :=
  continuous_iff_continuousAt.mpr (fun t => (derivative_D j t).continuousAt)

theorem continuous_DD (j : ℕ) : Continuous (DD j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    change Continuous (fun t => ((j:ℝ)+2)*D j t + t * DD j t)
    exact (continuous_const.mul (continuous_D j)).add (continuous_id'.mul ih)

theorem ode (j : ℕ) (t : ℝ) :
    (1-t^2)*DD j t - 2*t*D j t = - (j:ℝ)*((j:ℝ)+1)*L j t := by
  induction j with
  | zero => simp [D,DD]
  | succ j ih =>
    have h := derivative_relation j t
    rw [D] at h
    rw [DD,D,Nat.cast_succ]
    linear_combination t * ih - ((j:ℝ)+2) * h

end Thomson.Spherical.Zonal
