module

public import SphericalCrystallization.External.Triangular.Schwartz.FourierCLM
public import SphericalCrystallization.External.Triangular.Envelope.Analytic
public import WaveCommon

/-! Direct and transformed frequencies of the triangular construction
give uniform damping in the squared-radius plane. -/
@[expose] public section
noncomputable section
namespace Thomson.Email.Imported
open OAI.AtomicTriangular.Construction Complex

abbrev SpectralFamily := ℝ → C(Spectrum,ℂ) →L[ℂ] ℂ

def directWave (S : SpectralFamily) (k : ℝ) (u : ℝ) (s : ℂ) :=
  Complex.exp (-(Real.pi:ℂ)*k*s) * S u (phaseFunction s)

def dualWave (S : SpectralFamily) (k : ℝ) (hk : 0 < k) (u : ℝ) (s : ℂ) :=
  Complex.exp (-(Real.pi:ℂ)*OAI.AtomicTriangular.Construction.h*s) *
    S u (transformedFunction k OAI.AtomicTriangular.Construction.h hk s)

theorem direct_bound {S : SpectralFamily} (hS : BoundedSpectral S)
    (q : Fin 2) : WaveBound (directWave S (damping q)) := by
  let B : C(Spectrum,ℂ) := ⟨fun t => I * Real.pi * (t.val:ℂ),by fun_prop⟩
  have hk : 1 ≤ Real.pi * damping q := by
    fin_cases q <;> norm_num [damping,OAI.AtomicTriangular.Construction.h,H] <;>
      linarith only [Real.pi_gt_three]
  apply hS.damped phaseFunction (ContinuousMap.const _ 1) B
    (-(Real.pi:ℂ)*damping q) differentiable_phaseFunction
  · intro t
    change (I * Real.pi * (t.val:ℂ) + -(Real.pi:ℂ)*damping q).re ≤ -1
    simp only [add_re,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,neg_re,neg_im]
    linarith only [hk]
  · intro s t
    rw [ContinuousMap.const_apply,one_mul]
    rfl


theorem dual_bound {S : SpectralFamily} (hS : BoundedSpectral S)
    (q : Fin 2) : WaveBound (dualWave S (damping q) (damping_pos q)) := by
  let k := damping q
  let v := OAI.AtomicTriangular.Construction.h
  let hk : 0 < k := damping_pos q
  apply hS.damped (transformedFunction k v hk) (lambdaFunction k hk)
    (zetaFunction k v hk) (-(Real.pi:ℂ)*v) (differentiable_transformedFunction k v hk)
  · intro t
    have ht : |t.val| ≤ 5/6 := abs_le.mpr t.property
    have hx : 1 ≤ Real.pi*k*Xwave k |t.val| := damping_Xwave_lower q (abs_nonneg _) ht
    have e : Xwave k |t.val| = Xwave k t.val := by simp [Xwave,waveDen]
    rw [e] at hx
    change (I * Real.pi * zeta k v t.val + -(Real.pi:ℂ)*v).re ≤ -1
    rw [add_re,wavePhase_re]
    have er : (-(Real.pi:ℂ)*v).re = -Real.pi*v := by simp
    rw [er]
    linarith only [hx]
  · intro s t
    rw [transformedFunction_apply]
    rfl

end Thomson.Email.Imported

