module

public import CompactPair
public import CompactAverage
public import HankelAngular
public import CompactPolar

@[expose] public section

/-! The transform of the specific compact radial correction in the draft. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory

theorem hankel_identity (s : ℝ) : Qsymbol s = hankel Qspace s := by
  have id := average_swap s _ qTent_pair_integrable
  simp only [angular_eval, ← qHat_pair, spatial_polar] at id
  rw [Qsymbol,id]
  field_simp

theorem correction_lower (s : ℝ) :
    1/(60*(1+s^2)^2) ≤ hankel Qspace s := (symbol_lower s).trans_eq (hankel_identity s)

end Thomson.Email
