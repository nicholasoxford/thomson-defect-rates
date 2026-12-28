module

public import GoelPhase
public import GeoDevelop
public import AtlasWindow
public import AtlasSurface

@[expose] public section

/-!
# Reduction to surface maps and oriented local differentials

All upper energy estimates are derived from geometric hypotheses.
The lower bound uses the polar rotation of a developed local frame
and the pointwise estimates on the smoothed fields.
-/
noncomputable section
namespace Thomson
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

namespace Competitor

def SmoothCharts : Prop :=
  ∃ D C L T J : ℝ, 0 ≤ C ∧ 2 ≤ L ∧ 0 ≤ T ∧ 0 < J ∧
    ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (s : Surface n k D C)
      (a : Param s.cells L), ∀ i, Nonempty (Window a i T J)

theorem SmoothCharts.matched (h : SmoothCharts) : MatchedCharts := by
  obtain ⟨D,C,L,T,J,hC,hL,hT,hJ,ev⟩ := h
  refine ⟨D,surfaceCost C,Window.total D L J,T,Window.total_nn _ _ _,hT,surfaceCost_nn hC,?_⟩
  filter_upwards [ev] with n data
  obtain ⟨k,s,a,windows⟩ := data
  exact ⟨k,s.cells,fun i => (windows i).map (Window.matchRow hL hJ)⟩

end Competitor

namespace DyadicGeo

def DevelopedInput : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ H B L w τ : ℝ,
    6 ≤ H ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ F : LocalFields, F.Pointwise x t (L*h n) j B ∧
          ∀ z, Collar x t H (angle M H) z → Developed (F.form j) z (angle M H)

theorem DevelopedInput.phase (fields : DevelopedInput) : PhaseInput := by
  intro M hm
  obtain ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,ev⟩ := fields M hm
  refine ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,?_⟩
  filter_upwards [ev] with n data
  intro x t hp top few j range
  obtain ⟨F,control,phase⟩ := data x t hp top few j range
  exact ⟨F,control,fun z h => (phase z h).frames.phase⟩

end DyadicGeo

theorem Email.rates_from_surface (A : Email.AtomicProfile)
    (charts : Competitor.SmoothCharts) (fields : DyadicGeo.DevelopedInput) :
    Email.SimultaneousRates ∧ Email.Schedule :=
  Email.rates_from_phase A charts.matched fields.phase

end Thomson

