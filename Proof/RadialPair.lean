module

public import RadialPairCore
public import RadialFourier

@[expose] public section

/-! The normalized Hankel identity follows from the Fourier swap alone. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set

theorem SwapPair.hankel_eigen {f g : XY → ℝ} (p : SwapPair f g)
    (s : ℝ) (hs : 0 ≤ s) :
    hankel (scaledRay f g) s = -2 * scaledRay f g (2*s) := by
  apply hankel_normalize _ _ (scaledRay_eval f g) _ s hs
  intro w _
  rw [← radial_fourier (radial_integrable_iff.mp p.delta_integrable)]
  exact p.delta_fourier w

end Thomson.Email

