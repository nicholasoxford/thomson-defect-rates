module

public import CellEven
public import CellNormalize

@[expose] public section

/-! # Rotation-invariant specialization of the neutral-cell sum -/
noncomputable section
namespace Thomson.Competitor.Planar
open Real Filter Set MeasureTheory

variable {μ : Measure Vec} [IsProbabilityMeasure μ] {g : Strain}

omit [IsProbabilityMeasure μ] in
theorem CellLaw.even (P : CellLaw μ) : EvenTiling μ := ⟨P.reflect,P.bounded,P.tile⟩

theorem CellLaw.summable (P : CellLaw μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    Summable (fun i => ∫ t in Ioi (0:ℝ), ‖heatRow μ g i t‖) :=
  P.even.summable hg hd

theorem CellLaw.hasSum (P : CellLaw μ) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    HasSum (fun i => term μ g (node i)) (ewald g) :=
  P.even.hasSum hg hd

theorem CellLaw.base (P : CellLaw μ) :
    HasSum (fun i => term μ Strain.zero (node i)) (-scale*Triangle.constant) := by
  rw [← ewald_zero]
  exact P.hasSum (by norm_num [Strain.norm2,Strain.zero]) (by norm_num [Strain.det,Strain.zero])

theorem CellLaw.quadratic (P : CellLaw μ) (g : Strain) (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) :
    J μ (√(2/√3)) g ≤ J μ (√(2/√3)) Strain.zero + response*g.norm2 := by
  have h := ewald_le hg hd
  rw [ewald_zero,← P.base.tsum_eq,← (P.hasSum hg hd).tsum_eq] at h
  exact h

theorem CellLaw.realize (P : CellLaw μ) :
    ∃ A : Input Triangle.constant, A.μ = μ := by
  obtain ⟨δ,B,w,hδ,hB,est⟩ := unrestricted_taylor response_nonneg P.quadratic
  exact ⟨⟨μ,inferInstance,P.rotate,δ,B,w,hδ,hB,P.base,est⟩,rfl⟩

end Thomson.Competitor.Planar

