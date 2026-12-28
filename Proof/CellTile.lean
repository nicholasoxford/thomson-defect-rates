module

public import CellTileBase
public import CellMass

@[expose] public section

/-! # Gaussian tiling by the parallelogram cell -/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory

theorem para_tile : Tiling para := by
  intro g hg hd t ht p
  have c : Continuous (fun x : Vec => gauss g t (x - p)) := by
    unfold gauss quad
    fun_prop
  rw [← gauss_lattice_mass hg hd ht p]
  exact para_sum c (gauss_lattice_integrable hg hd ht p)

end Thomson.Competitor.Planar
