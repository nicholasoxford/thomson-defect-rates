module

public import RadialSegment
public import BesselODE
public import JetFlux

@[expose] public section

/-! # Two radial integrations by parts at an arbitrary positive frequency
The segment error is independent of the frequency. The frequency-dependent
flux at the last endpoint vanishes on passage to infinity. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set Filter Topology

def wave (s r : ℝ) := Jzero (s*r)
def waveD (s r : ℝ) := s*Jone (s*r)

theorem wave_bound (s r : ℝ) : |wave s r| ≤ 1 := by simpa [wave] using Jzero_bound (s*r)

theorem wave_deriv (s r : ℝ) : HasDerivAt (wave s) (waveD s r) r := by
  apply ((Jzero_deriv _).comp r ((hasDerivAt_id' r).const_mul s)).congr_deriv
  simp [waveD,mul_comm]

theorem waveD_bound {s : ℝ} (hs : 0 < s) (r : ℝ) : |waveD s r| ≤ s := by
  rw [waveD,abs_mul,abs_of_pos hs]
  exact mul_le_of_le_one_right hs.le (by simpa using Jone_bound (s*r))

theorem waveD_deriv {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (waveD s) (-(s^2)*wave s r - waveD s r/r) r := by
  apply (((Jone_deriv (mul_pos hs hr)).comp r ((hasDerivAt_id' r).const_mul s)).const_mul s).congr_deriv
  unfold wave waveD
  field_simp

namespace Jet4
variable {f : Jet4} {a b K s : ℝ}

def boundary (f : Jet4) (s : ℝ) := f.flux s (wave s) (waveD s)

theorem segment (ha : 1 ≤ a) (ab : a ≤ b) (hk : 0 ≤ K) (hs : 0 < s)
    (smooth : ∀ r ∈ Icc a b, f.Smooth r) (bd : ∀ r ∈ Icc a b, f.Bound r (K/r^5)) :
    |(1+s^2)^2 * (∫ r in a..b, wave s r * (r*f.v r)) -
      (f.boundary s b - f.boundary s a)| ≤ 10*K/a^3 := by
  have rp (r : ℝ) (hr : r ∈ Icc a b) : 0 < r := zero_lt_one.trans_le (ha.trans hr.1)
  have cont : Continuous (wave s) := Jzero_cont.comp (continuous_const.mul continuous_id')
  have xv : ContinuousOn f.v (Icc a b) :=
    fun r hr => (smooth r hr).d0.continuousAt.continuousWithinAt
  have xo : ContinuousOn f.op2 (Icc a b) := by
    intro r hr
    have h := smooth r hr
    have hv := h.d0.continuousAt
    have hd := h.d1.continuousAt
    have he := h.d2.continuousAt
    have hg := h.d3.continuousAt
    have hx := h.c4
    have h0 := (rp r hr).ne'
    apply ContinuousAt.continuousWithinAt
    unfold op2
    fun_prop (disch := positivity)
  refine segment_error (E := fun r => wave s r*(r*f.op2 r))
    (zero_lt_one.trans_le ha) ab (by positivity)
    (cont.continuousOn.mul (continuous_id'.continuousOn.mul xv))
    (cont.continuousOn.mul (continuous_id'.continuousOn.mul xo)) ?_ ?_
  · intro r hr
    have hp := rp r hr
    rw [abs_mul,abs_mul,abs_of_pos hp]
    refine (mul_le_of_le_one_left (by positivity) (wave_bound s r)).trans ?_
    refine (mul_le_mul_of_nonneg_left (op2_bound (ha.trans hr.1) (bd r hr)) hp.le).trans_eq ?_
    field_simp
  · intro r hr
    exact (flux_deriv (rp r hr) (smooth r hr) (wave_deriv s r)
      (waveD_deriv hs (rp r hr))).congr_deriv (by ring)

theorem boundary_zero (hs : 0 < s)
    (bd : ∀ᶠ r in atTop, f.Bound r (K/r^5)) :
    Tendsto (f.boundary s) atTop (𝓝 0) := by
  have fade : Tendsto (fun r : ℝ => (10+s^2)*(1+s)*K/r^4) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).const_div_atTop _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ fade
  filter_upwards [bd,eventually_ge_atTop (1:ℝ)] with r bound hr
  have hr' := zero_lt_one.trans_le hr
  rw [Real.norm_eq_abs]
  refine (flux_bound hr bound hs (wave_bound _ _) (waveD_bound hs _)).trans_eq ?_
  field_simp

end Jet4
end Thomson.Email
