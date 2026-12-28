module

public import GoelTiles
public import GeoGerms

@[expose] public section

/-! # The angular velocity and the nonlinear remainder from a stretch tensor -/
noncomputable section
namespace Thomson
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

namespace DyadicGeo

def StretchInput : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ H B L w τ : ℝ,
    6 ≤ H ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ F : Stretch, F.Bounds x t (L*h n) j B ∧
          ∀ z, Collar x t H (angle M H) z → LatitudeCharts F j z (angle M H)

theorem StretchInput.developed (fields : StretchInput) : DevelopedInput := by
  intro M hm
  obtain ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,ev⟩ := fields M hm
  refine ⟨H,18*B,L,w,τ,hh,by linarith,hl,hw,ht,?_⟩
  filter_upwards [ev,eventually_gt_atTop 0] with n data hn
  intro x t hp top few j range
  obtain ⟨F,control,phase⟩ := data x t hp top few j range
  have hp : 0 < h n := by unfold h; positivity
  exact ⟨F.fields j,control.pointwise (mul_pos hl hp) hb,fun z hc => (phase z hc).developed⟩

end DyadicGeo

theorem Email.rates_from_stretch (A : Email.AtomicProfile)
    (charts : Competitor.TiledCharts) (fields : DyadicGeo.StretchInput) :
    Email.SimultaneousRates ∧ Email.Schedule :=
  Email.rates_from_tiles A charts fields.developed

end Thomson

