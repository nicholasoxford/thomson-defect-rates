module

public import CellRotate
public import CellMix

@[expose] public section

/-! # A finite rotation average of density cells

The probability assigned to a cell can overlap with others.
Its lattice translates sum to uniform area in the integrated tiling law.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory

def orbitLaw (μ : Measure Vec) : ℕ → Measure Vec
  | 0 => μ
  | k+1 => (orbitLaw μ k).map rot

variable {μ : Measure Vec}

theorem orbit_prob (p : IsProbabilityMeasure μ) : ∀ k, IsProbabilityMeasure (orbitLaw μ k)
  | 0 => p
  | k+1 => (Measure.isProbabilityMeasure_map_iff rot_continuous.aemeasurable).mpr (orbit_prob p k)

theorem orbit_tile (P : Tiling μ) : ∀ k, Tiling (orbitLaw μ k)
  | 0 => P
  | k+1 => Tiling.rotated (orbit_tile P k)

theorem orbit_bound {R : ℝ} (h : ∀ᵐ y ∂μ, quad Strain.zero y ≤ R) :
    ∀ k, ∀ᵐ y ∂orbitLaw μ k, quad Strain.zero y ≤ R
  | 0 => h
  | k+1 => by
    have c : Continuous (quad Strain.zero) := by unfold quad; fun_prop
    rw [orbitLaw,ae_map_iff rot_continuous.aemeasurable
      (measurableSet_le c.measurable measurable_const)]
    simp only [quad_zero_rot]
    exact orbit_bound h k

private theorem triple (μ : Measure Vec) : ((μ.map rot).map rot).map rot = μ.map Neg.neg := by
  have m := rot_continuous.measurable
  rw [Measure.map_map m m,Measure.map_map (m.comp m) m]
  exact congrArg (fun f => μ.map f) (funext rot_three)


theorem orbit_six (μ : Measure Vec) : orbitLaw μ 6 = μ := by
  change (((((μ.map rot).map rot).map rot).map rot).map rot).map rot = μ
  rw [triple,triple,Measure.map_map measurable_neg measurable_neg]
  simp

def rotateMix (μ : Measure Vec) := mix (fun i : Fin 6 => orbitLaw μ i.val)

theorem rotateMix_prob (p : IsProbabilityMeasure μ) : IsProbabilityMeasure (rotateMix μ) :=
  mix_prob (fun i => orbit_prob p i.val)

theorem rotateMix_inv (p : IsProbabilityMeasure μ) : (rotateMix μ).map rot = rotateMix μ := by
  apply mix_map (m := fun i => orbitLaw μ i.val) (fun i => orbit_prob p i.val)
    rot_continuous.measurable (Equiv.addRight (1 : Fin 6))
  intro i
  fin_cases i <;> first | rfl | exact orbit_six μ

theorem rotateMix_law (p : IsProbabilityMeasure μ)
    (h : ∃ R : ℝ, 1 ≤ R ∧ ∀ᵐ y ∂μ, quad Strain.zero y ≤ R) (P : Tiling μ) :
    CellLaw (rotateMix μ) where
  rotate := rotateMix_inv p
  reflect := by rw [← triple,rotateMix_inv p,rotateMix_inv p,rotateMix_inv p]
  bounded := by
    obtain ⟨R,r,hR⟩ := h
    exact ⟨R,r,mix_bound (m := fun i => orbitLaw μ i.val) fun i => orbit_bound hR i.val⟩
  tile := mix_tile (m := fun i => orbitLaw μ i.val) (fun i => orbit_prob p i.val)
    (fun i => orbit_tile P i.val)

end Thomson.Competitor.Planar

