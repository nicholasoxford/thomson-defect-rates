module

public import AtlasEdge
public import GoelMaps

@[expose] public section

/-! Use lattice matching away from cuts and a fixed guard near the cuts. -/
noncomputable section
namespace Thomson
open Filter
namespace Competitor

def CutCharts : Prop :=
  ∃ (D B L T J b ρ : ℝ) (m : ℕ) (hm : 2*(B+1) ≤ (4:ℝ)^m),
    0 ≤ B ∧ 2 ≤ L ∧ 0 ≤ T ∧ 0 < J ∧ 0 < ρ ∧
    ∀ᶠ n : ℕ in atTop, ∃ (K k : ℕ) (c : Cuts n K B) (a : Tiles c k D L),
      Interior (a.param hm) b ρ T J

theorem CutCharts.atlas (h : CutCharts) : Email.Atlas Planar.concrete := by
  obtain ⟨D,B,L,T,J,b,ρ,m,hm,hB,hL,hT,hJ,hp,ev⟩ := h
  refine ⟨D,surfaceCost (coverCost B m),rimAllowance D L b ρ T J,0,?_,le_rfl,
    surfaceCost_nn (by unfold coverCost; positivity),?_⟩
  · exact (rowConstant_nn (Window.total_nn D L J) hT).trans (le_max_left _ _)
  filter_upwards [ev] with n data
  obtain ⟨K,k,c,a,inside⟩ := data
  exact ⟨k,(a.surface hm).cells,inside.compared hL hp hJ⟩

theorem CutCharts.upper (h : CutCharts) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ n : ℕ in atTop,
      ∃ y : Config n, Feasible y ∧ Kernel.remainder y Triangle.constant ≤ G*n := by
  obtain ⟨_,_,_,_,hm,ht,hs,data⟩ := h.atlas
  exact eventual Planar.concrete hm ht hs data

end Competitor

theorem Email.rates_from_cuts (A : Email.AtomicProfile)
    (charts : Competitor.CutCharts) (fields : DyadicGeo.CollarInput) :
    Email.SimultaneousRates ∧ Email.Schedule :=
  Email.rates_from_planar A charts.atlas fields

end Thomson

