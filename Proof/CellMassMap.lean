module

public import CellKernel

@[expose] public section

/-!
# Unit-area real coordinates for the triangular lattice
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real

def latticeMap (u : Vec) : Vec :=
  (√(2/√3)*(u.1+u.2/2), √(2/√3)*√3*u.2/2)

end Thomson.Competitor.Planar
