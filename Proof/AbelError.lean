module

public import AbelSecant

@[expose] public section

/-!
# Slope correction in the inverse Abel kernel

The secant average is strictly positive. Thus its square root never vanishes,
including on the diagonal where the error itself vanishes.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

def slopeError (P : ℝ → ℝ) (x y : ℝ) :=
  P y / √(secantAvg P x y) - √(P y)

def slopeLoss (P Q : ℝ → ℝ) (x y : ℝ) :=
  P y * secantFirst Q x y / (2 * (√(secantAvg P x y))^3)

variable {P Q : ℝ → ℝ}

theorem secantAvg_pos (x y : ℝ) (c : Continuous P) (hp : ∀ r, 0 < P r) :
    0 < secantAvg P x y := by
  have ct : Continuous (fun t => P (x+t*(y-x))) := by fun_prop
  exact intervalIntegral.integral_pos zero_lt_one ct.continuousOn
    (fun _ _ => (hp _).le) ⟨0,⟨le_rfl,zero_le_one⟩,hp _⟩

theorem secantFirst_nonneg (x y : ℝ) (hq : ∀ r, 0 ≤ Q r) :
    0 ≤ secantFirst Q x y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ ht =>
    mul_nonneg (sub_nonneg.mpr ht.2) (hq _)

theorem continuous_uncurry_slopeError (c : Continuous P) (hp : ∀ r, 0 < P r) :
    Continuous (Function.uncurry (slopeError P)) := by
  have h1 := c.comp (continuous_snd (X := ℝ))
  have h2 := (continuous_uncurry_secantAvg c).sqrt
  exact (h1.div h2 (fun p =>
    (sqrt_pos_of_pos (secantAvg_pos p.1 p.2 c hp)).ne')).sub h1.sqrt

theorem continuous_uncurry_slopeLoss (cp : Continuous P) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) : Continuous (Function.uncurry (slopeLoss P Q)) := by
  have h1 := (cp.comp (continuous_snd (X := ℝ))).mul (continuous_uncurry_secantFirst cq)
  have h2 := (continuous_const (y := (2:ℝ))).mul ((continuous_uncurry_secantAvg cp).sqrt.pow 3)
  exact h1.div h2 fun p => mul_ne_zero two_ne_zero
    (pow_ne_zero 3 (sqrt_pos_of_pos (secantAvg_pos p.1 p.2 cp hp)).ne')

theorem slopeLoss_nonneg (x y : ℝ) (hp : ∀ r, 0 < P r) (hq : ∀ r, 0 ≤ Q r) :
    0 ≤ slopeLoss P Q x y :=
  div_nonneg (mul_nonneg (hp y).le (secantFirst_nonneg x y hq))
    (by positivity)

theorem slopeError_diag (P : ℝ → ℝ) (y : ℝ) : slopeError P y y = 0 := by
  simp [slopeError,secantAvg,Real.div_sqrt]

theorem slopeError_deriv (x y : ℝ) (d : ∀ r, HasDerivAt P (Q r) r)
    (c : Continuous Q) (hp : ∀ r, 0 < P r) :
    HasDerivAt (fun z => slopeError P z y) (-slopeLoss P Q x y) x := by
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  have pos := secantAvg_pos x y cp hp
  have nz := (sqrt_pos_of_pos pos).ne'
  have sq := (secantAvg_deriv x y d c).sqrt pos.ne'
  apply (((hasDerivAt_const x (P y)).div sq nz).sub_const (√(P y))).congr_deriv
  unfold slopeLoss
  field_simp
  ring

end Thomson.Email
