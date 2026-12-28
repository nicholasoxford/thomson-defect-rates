module

public import AtomicImportedCombination
public import AtomicImportedSpectral
public import RadialControl

@[expose] public section

/-! Entire continuation, uniform real and disk estimates for the clamped
triangular construction. No import of the energy inequality is needed. -/
noncomputable section
namespace Thomson.Email.Imported
open OAI.AtomicTriangular.Construction

def spectralDifference (u : ℝ) (s : ℂ) :=
  combined (input 1) (input 0) u s - combined (input 0) (input 1) u s

theorem spectral_bound : WaveBound spectralDifference :=
  (combined_bound (tail_bounded 1) (finite_bounded 1) (tail_bounded 0) (finite_bounded 0)).sub
    (combined_bound (tail_bounded 0) (finite_bounded 0) (tail_bounded 1) (finite_bounded 1))

def scaledMember (i j : Fin 2) (u : ℝ) (x : XY) :=
  waveWeight (Q 1) (max 1 u) * pairSchwartz (input i u) (input j u) x

theorem difference_real (u r : ℝ) :
    (rayFamily spectralDifference (Q 1) u r).re =
      profiled (scaledMember 0 1) (scaledMember 1 0) u r := by
  have eq : radial (radialPoint r) = radialSquared r := rescale_radial r
  rw [rayFamily,profileSquare_real,← eq,spectralDifference,Complex.re_ofReal_mul,
    Complex.sub_re,combined_real,combined_real,mul_sub]
  rfl

theorem large_envelope :
    RayEnvelope (profiled (scaledMember 0 1) (scaledMember 1 0)) spectralDifference (Q 1) :=
  ⟨spectral_bound.joint,spectral_bound.entire,difference_real,spectral_bound.uniform⟩

theorem large_spatial : SpatialData (profiled (scaledMember 0 1) (scaledMember 1 0)) :=
  large_envelope.spatial Q_one_pos

theorem large_analytic : HolomorphicData (profiled (scaledMember 0 1) (scaledMember 1 0)) :=
  large_envelope.analytic Q_one_pos

end Thomson.Email.Imported

