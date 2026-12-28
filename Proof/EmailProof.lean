module

public import EmailRates
public import ZonalDiag
public import ZonalDistinct
public import ZonalSelf
public import TriangleTheta

@[expose] public section

/-!
# Remaining hypotheses for the two manuscripts

The harmonic family, including its addition formula, is constructed here.
The coefficient is the triangular theta integral for the ordered energy.
The three rates still depend on the assumptions displayed below.
-/
noncomputable section
namespace Thomson.Email
open Filter Topology

theorem product_formula : ZonalBasis.Reproduces :=
  ZonalSelf.kernels Spherical.zonal_distinct (ZonalSelf.diag Spherical.zonal_distinct)

def sphericalModes : Spherical.Modes ℕ := ZonalBasis.modes product_formula

theorem modes_exist : Nonempty (Spherical.Modes ℕ) := ⟨sphericalModes⟩

theorem lower_penalty (P : Deficit Triangle.constant)
    (kernels : ∀ᶠ n in atTop, Nonempty (Transfer P n)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ x, Trade.cost n x ≤
      D*(1+h n*Trade.remainder Triangle.constant n x) :=
  penalty sphericalModes P kernels

theorem conditional (P : Deficit Triangle.constant)
    (kernels : ∀ᶠ n in atTop, Nonempty (Transfer P n))
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : Claims Triangle.constant :=
  reduce sphericalModes P kernels cell charts field

end Thomson.Email
