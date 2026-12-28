module

public import RadialPairCore
public import AtomicProfile

@[expose] public section

/-! Normalization of the large-parameter radial Fourier pair. The
interpolation margins are in a squared-radius coordinate. -/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory

def radialPoint (r : ℝ) := ray (r / fourierScale)
def radialSquared (r : ℝ) := (r / LocalGap.spacing)^2

theorem scaled_norm (r : ℝ) : ‖radialPoint r‖^2 = r^2 / (4*π) := by
  rw [radialPoint,ray_norm,sq_abs,div_pow,fourierScale_square]

theorem rescale_radial (r : ℝ) :
    (√3 / 2) * ‖radialPoint r‖^2 = radialSquared r := by
  rw [scaled_norm,radialSquared,div_pow,LocalGap.spacing,Real.sq_sqrt (by positivity)]
  field_simp
  ring
 
theorem gaussian_scaled (u r : ℝ) :
    exp (-π*u^2*‖radialPoint r‖^2) = gaussian u r := by
  rw [scaled_norm,gaussian]
  congr 1
  field_simp

theorem scaledRay_le {u r : ℝ} {f g : XY → ℝ}
    (minor : ∀ x, f x ≤ exp (-π*u^2*‖x‖^2)) :
    g (radialPoint r) ≤ gaussian u r + scaledRay f g r := by
  have m := minor (radialPoint r)
  rw [gaussian_scaled] at m
  change _ ≤ gaussian u r + (g (radialPoint r) - f (radialPoint r))
  linarith only [m]

def waveZ (a : ℝ) := 1 / (π * (a/(√3/2) - 17/50))
def waveAmp (q a v : ℝ) :=
  exp (-π*(17/50)*v) / (q * waveZ a * exp (1 / waveZ a))

theorem waveZ_den_pos {a : ℝ} (ha : 1 ≤ a) : 0 < π * (a/(√3/2) - 17/50) := by
  apply mul_pos pi_pos
  rw [sub_pos,lt_div_iff₀ (by positivity)]
  have h : √3 ≤ (2:ℝ) := by rw [sqrt_le_iff]; norm_num
  linarith only [h,ha]

theorem waveZ_pos {a : ℝ} (ha : 1 ≤ a) : 0 < waveZ a :=
  one_div_pos.mpr (waveZ_den_pos ha)

theorem waveAmp_floor {q : ℝ} (hq : 0 < q) :
    ∃ k : ℝ, 0 < k ∧ ∀ a ∈ Icc (1:ℝ) 2, ∀ v ∈ Icc (0:ℝ) 3, k ≤ waveAmp q a v := by
  let s := Icc (1:ℝ) 2 ×ˢ Icc (0:ℝ) 3
  have ne : s.Nonempty := ⟨(1,0),by norm_num [s]⟩
  have c : ContinuousOn (fun p : ℝ × ℝ => waveAmp q p.1 p.2) s := by
    intro p hp
    have z : 0 < waveZ p.1 := waveZ_pos hp.1.1
    have cz : ContinuousAt (fun p : ℝ × ℝ => waveZ p.1) p := by
      unfold waveZ
      exact continuousAt_const.div (by fun_prop) (waveZ_den_pos hp.1.1).ne'
    have ci : ContinuousAt (fun y : ℝ × ℝ => 1 / waveZ y.1) p := continuousAt_const.div cz z.ne'
    have ce : ContinuousAt (fun y : ℝ × ℝ => exp (1 / waveZ y.1)) p := Real.continuous_exp.continuousAt.comp ci
    apply ContinuousAt.continuousWithinAt
    exact (show ContinuousAt (fun p : ℝ × ℝ => exp (-π*(17/50)*p.2)) p by fun_prop).div
      ((continuousAt_const.mul cz).mul ce)
      (mul_pos (mul_pos hq z) (exp_pos _)).ne'
  obtain ⟨p,hp,least⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ne c
  have z := waveZ_pos hp.1.1
  refine ⟨waveAmp q p.1 p.2,div_pos (exp_pos _) (by positivity),?_⟩
  exact fun a ha v hv => least (show (a,v) ∈ s from ⟨ha,hv⟩)

end Thomson.Email

