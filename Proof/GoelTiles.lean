module

public import GoelSurface
public import AtlasTiles

@[expose] public section

/-! # Conditional rates from tiles, differential data and the analytic profile -/
noncomputable section
namespace Thomson
open Filter

namespace Competitor

def TiledCharts : Prop :=
  ∃ (D B L T J : ℝ) (m : ℕ) (hm : 2*(B+1) ≤ (4:ℝ)^m),
    0 ≤ B ∧ 2 ≤ L ∧ 0 ≤ T ∧ 0 < J ∧
    ∀ᶠ n : ℕ in atTop, ∃ (K k : ℕ) (c : Cuts n K B) (a : Tiles c k D L),
      ∀ i, Nonempty (Window (a.param hm) i T J)

theorem TiledCharts.smooth (h : TiledCharts) : SmoothCharts := by
  obtain ⟨D,B,L,T,J,m,hm,hB,hL,hT,hJ,ev⟩ := h
  refine ⟨D,coverCost B m,L,T,J,by unfold coverCost; positivity,hL,hT,hJ,?_⟩
  filter_upwards [ev] with n data
  obtain ⟨K,k,c,a,windows⟩ := data
  exact ⟨k,a.surface hm,a.param hm,windows⟩

end Competitor

theorem Email.rates_from_tiles (A : Email.AtomicProfile)
    (charts : Competitor.TiledCharts) (fields : DyadicGeo.DevelopedInput) :
    Email.SimultaneousRates ∧ Email.Schedule :=
  Email.rates_from_surface A charts.smooth fields

end Thomson

