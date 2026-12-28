module

public import CellCentered
public import CellOrbit
public import CellSums

@[expose] public section

/-!
# An unconditional planar input at the triangular constant

The six rotated translates of a centered unit parallelogram have equal
weight. Each family tiles separately. The resulting density has bounded
support and every symmetry required of the planar law.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory

def density := rotateMix centered

theorem density_prob : IsProbabilityMeasure density := rotateMix_prob centered_prob

theorem density_law : CellLaw density :=
  rotateMix_law centered_prob centered_bounded centered_tile

theorem density_sum :
    HasSum (fun i => term density Strain.zero (node i)) (-scale*Triangle.constant) := by
  let := density_prob
  exact density_law.base

theorem density_upper (g : Strain) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    J density (√(2/√3)) g ≤ -scale*Triangle.constant + response*g.norm2 := by
  let := density_prob
  have e : J density (√(2/√3)) Strain.zero = -scale*Triangle.constant := density_sum.tsum_eq
  exact (density_law.quadratic g hg hd).trans_eq (by rw [e])

theorem density_realized : ∃ A : Input Triangle.constant, A.μ = density := by
  let := density_prob
  exact density_law.realize

def concrete : Input Triangle.constant := Classical.choose density_realized

theorem concrete_law : concrete.μ = density := Classical.choose_spec density_realized

end Thomson.Competitor.Planar

