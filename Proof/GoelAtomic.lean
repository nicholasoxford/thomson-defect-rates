module

public import AtomicAssembly
public import GoelEmail

@[expose] public section

/-! # Combined theorem using only the Gaussian interpolation input
on the planar side of the lower energy estimate.

Construction of the family and of the inverse Abel transfer, the two
upper comparison inputs and the field construction remain open.
-/
noncomputable section
namespace Thomson.Email
open Filter

theorem from_atomic (A : AtomicProfile)
    (abel : ∀ᶠ n in atTop, Nonempty (AbelData (compact A.deficiency n) n))
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : SimultaneousRates ∧ Schedule :=
  email A.plane A.tail_decay abel cell charts field

end Thomson.Email
