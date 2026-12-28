module

public import AbelSolution
public import GoelProjection

@[expose] public section

/-! Conditional rates for the email and Goel's v3 simultaneous test.
The inverse projection has been constructed. The Gaussian interpolation
profile, planar comparison, spherical charts and field remain inputs.
-/
noncomputable section
namespace Thomson.Email

theorem rates_from_profile (A : AtomicProfile)
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : SimultaneousRates ∧ Schedule :=
  rate_reduction A A.inverse cell charts field

end Thomson.Email

