module

public import GoelAngular
public import GeoCollar
public import InverseTolerance

@[expose] public section

/-! Remaining geometric input in terms of pointwise estimates and a period
on circles with a verified collar of clean sites. -/
noncomputable section
namespace Thomson
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

namespace DyadicGeo

def CollarInput : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ H B L w τ : ℝ,
    6 ≤ H ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ F : LocalFields, F.Pointwise x t (L*h n) j B ∧
          ∀ z, Collar x t H (angle M H) z → ∃ k : ℤ,
            |CapLip.average (angle M H) (F.curvature j) z| =
              |(k:ℝ)*(π/3)-2*π*cos (angle M H)|

theorem CollarInput.localInput (fields : CollarInput) : LocalInput := by
  intro M hm
  obtain ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,ev⟩ := fields M hm
  have lim : Tendsto (fun n => H*h n/2) atTop (𝓝 0) := by
    simpa using (h_zero.const_mul H).div_const 2
  refine ⟨H,B,L,w,min τ (1/1000),by linarith,hb,hl,hw,by positivity,?_⟩
  filter_upwards [ev,eventually_gt_atTop 0,Flux.small_eventually,
    lim.eventually (ge_mem_nhds zero_lt_one)] with n data hn small thin
  intro x t hp top few j range
  obtain ⟨F,control,period⟩ := data x t hp (le_min_iff.mp top).1 few j range
  exact ⟨F,control.control (mul_nonneg hl.le (h_pos hn).le),
    fun z hfree => period z (hfree.collar hn small (le_min_iff.mp top).2 hh thin)⟩

end DyadicGeo

theorem Email.rates_from_collar (A : Email.AtomicProfile)
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Email.Atlas cell)
    (field : DyadicGeo.CollarInput) : Email.SimultaneousRates ∧ Email.Schedule :=
  Email.rates_from_local A cell charts field.localInput

end Thomson

