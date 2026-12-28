module

public import GoelPlanar
public import AtlasRows
public import GeoBoundary

@[expose] public section

/-!
# Geometric reductions with single-cell matching and local rotations

Quantization follows from local rotations and the cap boundary identity.
The construction of the rotations and the pointwise estimates on the
fields remain obligations, as do the spherical cell charts.
-/
noncomputable section
namespace Thomson
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

namespace DyadicGeo

def PhaseInput : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ H B L w τ : ℝ,
    6 ≤ H ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ F : LocalFields, F.Pointwise x t (L*h n) j B ∧
          ∀ z, Collar x t H (angle M H) z → ChartPhase (F.form j) z (angle M H)

theorem PhaseInput.collar (fields : PhaseInput) : CollarInput := by
  intro M hm
  obtain ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,ev⟩ := fields M hm
  refine ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,?_⟩
  filter_upwards [ev] with n data
  intro x t hp top few j range
  obtain ⟨F,control,phase⟩ := data x t hp top few j range
  exact ⟨F,control,fun z h => (phase z h).period control.form_c1⟩

end DyadicGeo

theorem Email.rates_from_phase (A : Email.AtomicProfile)
    (charts : Competitor.MatchedCharts) (fields : DyadicGeo.PhaseInput) :
    Email.SimultaneousRates ∧ Email.Schedule :=
  Email.rates_from_planar A charts.atlas fields.collar

end Thomson

