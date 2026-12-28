module

public import AbelWave
public import AbelFlatRows
public import MehlerRows
public import MehlerMass

@[expose] public section

/-! # From equality of Abel projections to all spherical moments
The singular kernels are integrable in the angular variable. A uniform
row bound justifies exchanging the two integrals for every frequency.
No positivity of the radial densities is needed for this identity. -/
noncomputable section
namespace Thomson.Email
open Real Set Filter Topology MeasureTheory Legendre AnalyticEnergy

variable {a y : ℝ} {W f w : ℝ → ℝ}

theorem spherical_row (ha : 0 < a) (hy : y ∈ Ioo (0:ℝ) (3/(2*a))) (j : ℕ) :
    (∫ u in Ioo 0 (π/a), cos ((((j:ℝ)+1/2)*a)*u) * abelK y (xi a u)) =
      π/2 * L j (1-a^2*y^2/2) := by
  obtain ⟨le,out⟩ := curved_upper ha hy.1 hy.2
  have small : a*y/2 < 1 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2*a)).mp hy.2]
  refine Eq.trans ?_ (spherical_wave ha hy.1 small j)
  apply (extend_row (g := fun u => cos ((((j:ℝ)+1/2)*a)*u) * abelK y (xi a u)) le ?_).1
  intro u hu top
  rw [abelK_zero hy.1.le (out u hu top),mul_zero]

theorem curved_transform (ha : 0 < a) (cont : ContinuousOn f (Icc (-1) 1))
    (chord : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1-d^2/2) = d⁻¹ - W (d/a)/a)
    (off : ∀ y : ℝ, 3/(2*a) ≤ y → W y = 0) (j : ℕ) :
    π/2 * transferredMoment a W j =
    ∫ u in Ioo 0 (π/a), cos ((((j:ℝ)+1/2)*a)*u)*projection (3/(2*a)) W (xi a u) := by
  rw [moment_short ha off,← (curved_rows ha).swap (chord_integrable ha cont chord),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [spherical_row ha hr]
  ring

theorem from_projection (ha : 0 < a) (cont : ContinuousOn f (Icc (-1) 1))
    (chord : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1-d^2/2) = d⁻¹ - W (d/a)/a)
    (off : ∀ y : ℝ, 3/(2*a) ≤ y → W y = 0)
    (finite : massFinite w) (cut : ∀ r, π/a ≤ r → w r = 0)
    (proj : ∀ u ∈ Ioo (0:ℝ) (π/a),
      projection (3/(2*a)) W (xi a u) = projection (π/a) w u) (j : ℕ) :
    transferredMoment a W j = hankel w (((j:ℝ)+1/2)*a) := by
  apply mul_left_cancel₀ pi_div_two_pos.ne'
  rw [curved_transform ha cont chord off,flat_transform (by positivity) finite cut]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [proj u hu]

end Thomson.Email
