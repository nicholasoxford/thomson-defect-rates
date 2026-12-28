module

public import GoelStretch
public import GeoChartMap

@[expose] public section

/-! # Compatible ambient maps imply the column differential equations -/
noncomputable section
namespace Thomson
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

namespace DyadicGeo

def MapInput : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ H B L w τ : ℝ,
    6 ≤ H ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ F : Stretch, F.Bounds x t (L*h n) j B ∧
          ∀ z, Collar x t H (angle M H) z →
            ∃ (G : MapFamily) (hs : 0 < sin (angle M H)), G.Models F j z (angle M H) hs

theorem MapInput.stretch (fields : MapInput) : StretchInput := by
  intro M hm
  obtain ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,ev⟩ := fields M hm
  refine ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,?_⟩
  filter_upwards [ev] with n data
  intro x t hp top few j range
  obtain ⟨F,control,phase⟩ := data x t hp top few j range
  refine ⟨F,control,fun z hc => ?_⟩
  obtain ⟨G,_,h⟩ := phase z hc
  exact G.charts h

end DyadicGeo

theorem Email.rates_from_maps (A : Email.AtomicProfile)
    (charts : Competitor.TiledCharts) (fields : DyadicGeo.MapInput) :
    Email.SimultaneousRates ∧ Email.Schedule :=
  Email.rates_from_stretch A charts fields.stretch

end Thomson

