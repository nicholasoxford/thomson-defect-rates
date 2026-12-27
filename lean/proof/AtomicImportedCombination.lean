module

public import SphericalCrystallization.External.Triangular.Schwartz.FourierPair
public import AtomicImportedWave

/-! A direct and a transformed spectrum give one unnormalized side. -/
@[expose] public section
noncomputable section
namespace Thomson.Email.Imported
open OAI.AtomicTriangular.Construction

def combined (A B : ℝ → InputCoefficients) (u : ℝ) (s : ℂ) :=
  (directWave (fun v => tailSpectral (A v)) OAI.AtomicTriangular.Construction.h u s +
    directWave (fun v => finiteSpectral (A v)) H u s) +
  (dualWave (fun v => tailSpectral (B v)) OAI.AtomicTriangular.Construction.h
      OAI.AtomicTriangular.Construction.h_pos u s +
    dualWave (fun v => finiteSpectral (B v)) H H_pos u s)

theorem combined_bound {A B : ℝ → InputCoefficients}
    (at₀ : BoundedSpectral (fun v => tailSpectral (A v)))
    (af : BoundedSpectral (fun v => finiteSpectral (A v)))
    (bt : BoundedSpectral (fun v => tailSpectral (B v)))
    (bf : BoundedSpectral (fun v => finiteSpectral (B v))) :
    WaveBound (combined A B) :=
  ((direct_bound at₀ 0).add (direct_bound af 1)).add
    ((dual_bound bt 0).add (dual_bound bf 1))

theorem combined_real (A B : ℝ → InputCoefficients) (u : ℝ) (x : Plane) :
    (combined A B u (radial x)).re = pairSchwartz (A u) (B u) x := by
  rw [pairSchwartz_apply,pairComplex,Pi.add_apply,inputComplex_spectral,outputComplex,
    transformedInput,mul_add]
  rfl

end Thomson.Email.Imported

