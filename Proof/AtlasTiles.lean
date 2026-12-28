module

public import AtlasCuts
public import AtlasSurface
public import AtlasWindow

@[expose] public section

/-! # From area-preserving tiles and finite seams to a surface -/
noncomputable section
namespace Thomson.Competitor
open Planar MeasureTheory Real
attribute [local instance] sphereMeas sphereBorel

variable {n k K m : ℕ} {D L B : ℝ} {c : Cuts n K B}

/-- The reference origin selects the site. The image law on each tile
is area, so no separate perimeter convention or mass hypothesis is needed. -/
structure Tiles (c : Cuts n K B) (k : ℕ) (D L : ℝ) where
  map : Fin k → Vec → Center
  patch : Fin k → Set Center
  bound : 0 ≤ D
  inj : Function.Injective (fun i => map i 0)
  measurable : ∀ i, Measurable (map i)
  meas : ∀ i, MeasurableSet (patch i)
  overlap : ∀ i j, i ≠ j → area n (patch i ∩ patch j) = 0
  push : ∀ i, centered.map (map i) = (area n).restrict (patch i)
  diameter : ∀ i z, z ∈ patch i → radius n * dist z (map i 0) ≤ D
  thick : ∀ i, 1 ≤ c.d (map i 0)
  cover : ∀ z, D < c.d z → ∃ i, z ∈ patch i
  paths : ∀ i, ∀ᵐ u ∂centered,
    Nonempty (PathData (ray n (map i) u) L (c.d (map i 0) ^ 2)⁻¹)

namespace Tiles

variable (a : Tiles c k D L)

theorem mass (i : Fin k) : area n (a.patch i) = 1 := by
  have eq := congrArg (fun μ : Measure Center => μ Set.univ) (a.push i)
  simp only [Measure.map_apply (a.measurable i) MeasurableSet.univ, Set.preimage_univ,
    centered_prob.measure_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at eq
  exact eq.symm

def surface (hm : 2*(B+1) ≤ (4:ℝ)^m) : Surface n k D (coverCost B m) where
  point i := a.map i 0
  patch := a.patch
  d := c.d
  size := c.size
  bound_D := a.bound
  bound_C := by have h := c.pos; unfold coverCost; positivity
  inj := a.inj
  meas := a.meas
  overlap := a.overlap
  mass := a.mass
  continuous := c.continuous
  nonneg := c.nonneg
  lip := c.lip
  diameter := a.diameter
  thick := a.thick
  cover := a.cover
  tubes := c.tubes hm

def param (hm : 2*(B+1) ≤ (4:ℝ)^m) : Param (a.surface hm).cells L where
  map := a.map
  meas := a.measurable
  zero _ := rfl
  center _ := rfl
  push i := (a.push i).trans ((a.surface hm).cells_restrict i).symm
  paths := a.paths

end Tiles
end Thomson.Competitor

