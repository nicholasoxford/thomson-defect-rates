module

public import GoelCollar
public import CellConcrete
public import RadialControl

@[expose] public section

/-! The planar Taylor bound and energy constant no longer occur as inputs. -/
noncomputable section
namespace Thomson.Email

theorem rates_from_planar (A : AtomicProfile)
    (charts : Atlas Competitor.Planar.concrete)
    (field : DyadicGeo.CollarInput) : SimultaneousRates ∧ Schedule :=
  rates_from_collar A Competitor.Planar.concrete charts field


theorem rates_from_interpolant {f g : ℝ → XY → ℝ} {q : ℝ} {K : ℝ → ℂ → ℂ}
    (I : Interpolant f g q) (continuation : RayEnvelope (profiled f g) K q)
    (charts : Atlas Competitor.Planar.concrete)
    (field : DyadicGeo.CollarInput) : SimultaneousRates ∧ Schedule :=
  rates_from_planar (I.assembled continuation) charts field

end Thomson.Email
