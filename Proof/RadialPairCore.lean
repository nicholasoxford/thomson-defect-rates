module

public import HankelGaussian
public import RadialScale

@[expose] public section

/-! Reduction of a real Fourier pair on the Euclidean plane to one
radial Fourier eigenfunction on the complex plane. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set
open scoped FourierTransform

abbrev XY := EuclideanSpace ℝ (Fin 2)

def toXY : ℂ ≃ₗᵢ[ℝ] XY := Complex.orthonormalBasisOneI.repr
def ray (r : ℝ) : XY := toXY (r:ℂ)

@[simp] theorem ray_zero : ray 0 = 0 := by simp [ray]

@[simp] theorem ray_norm (r : ℝ) : ‖ray r‖ = |r| := by
  rw [ray,toXY.norm_map,Complex.norm_real,Real.norm_eq_abs]

def deltaRay (f g : XY → ℝ) (r : ℝ) := g (ray r) - f (ray r)
def scaledRay (f g : XY → ℝ) (r : ℝ) := deltaRay f g (r / fourierScale)

theorem scaledRay_eval (f g : XY → ℝ) (r : ℝ) :
    scaledRay f g (fourierScale*r) = deltaRay f g r := by
  rw [scaledRay,mul_div_cancel_left₀ _ fourierScale_pos.ne']

theorem scaledRay_zero (f g : XY → ℝ) : scaledRay f g 0 = g 0 - f 0 := by
  simp [scaledRay,deltaRay]

structure SwapPair (f g : XY → ℝ) : Prop where
  int_f : Integrable f
  int_g : Integrable g
  rad_f : ∀ x y, ‖x‖ = ‖y‖ → f x = f y
  rad_g : ∀ x y, ‖x‖ = ‖y‖ → g x = g y
  ft_f : ∀ w : XY, 𝓕 (fun x => (f x : ℂ)) w = (g w : ℂ)
  ft_g : ∀ w : XY, 𝓕 (fun x => (g x : ℂ)) w = (f w : ℂ)

namespace SwapPair
variable {f g : XY → ℝ} (p : SwapPair f g)
include p

theorem eval_norm (z : ℂ) :
    deltaRay f g ‖z‖ = g (toXY z) - f (toXY z) := by
  have e : ‖ray ‖z‖‖ = ‖toXY z‖ := by rw [ray_norm,abs_norm,toXY.norm_map]
  exact congrArg₂ (· - ·) (p.rad_g _ _ e) (p.rad_f _ _ e)

theorem delta_integrable : Integrable (fun z : ℂ => deltaRay f g ‖z‖) := by
  simp_rw [p.eval_norm]
  exact (toXY.measurePreserving.integrable_comp_emb
    toXY.toHomeomorph.measurableEmbedding).mpr (p.int_g.sub p.int_f)

theorem delta_fourier (w : ℝ) :
    (𝓕 (fun z : ℂ => (deltaRay f g ‖z‖ : ℂ)) (w:ℂ)).re = -deltaRay f g w := by
  have ih : Integrable (fun x => (g x : ℂ)) := p.int_g.ofReal
  have ik : Integrable (fun x => (f x : ℂ)) := p.int_f.ofReal
  have shift (u : XY) :
      𝓕 (fun x => (g x : ℂ) - (f x : ℂ)) u = (f u : ℂ) - (g u : ℂ) := by
    rw [← p.ft_g u,← p.ft_f u]
    simp only [Real.fourier_eq,smul_sub]
    rw [integral_sub ((Real.fourierIntegral_convergent_iff u).mpr ih)
      ((Real.fourierIntegral_convergent_iff u).mpr ik)]
  have eq : (fun z : ℂ => (deltaRay f g ‖z‖ : ℂ)) =
      (fun x : XY => (g x : ℂ) - (f x : ℂ)) ∘ toXY := by
    funext z
    rw [p.eval_norm,Complex.ofReal_sub]
    rfl
  rw [eq,Real.fourier_comp_linearIsometry,shift,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_re,deltaRay,neg_sub]
  rfl

end SwapPair
end Thomson.Email

