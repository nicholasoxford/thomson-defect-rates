module

public import ProjectionBridge
public import GoelAtomic

@[expose] public section

/-! # Conditional rate theorem for the manuscript and v3 definitions

No tail bound or spectral transfer identity appears in this statement.
The interpolation family and the real-space inverse are still required,
as are the planar cell, upper estimate by charts and geometric field.
-/
noncomputable section
namespace Thomson.Email

theorem rate_reduction (A : AtomicProfile) (inv : A.Inverse)
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : SimultaneousRates ∧ Schedule :=
  from_atomic A (A.abelData inv) cell charts field

end Thomson.Email
