module

public import AtomicImportedProof
public import GeoFastRates
public import AtlasGlobeFinish

@[expose] public section

/-!
# The three claims for minimum configurations

The upper estimate is proved separately for competitors. This file
records the assertions for the two cyclic tests, the simultaneous test
and the minimum ordered energy. All scales use the original unit sphere.
-/
noncomputable section
namespace Thomson.Email.Verified
open Filter Topology Real

theorem all_rates : SimultaneousRates ∧ Schedule :=
  Imported.rates Competitor.Cylinder.Globe.atlas DyadicGeo.ShellMix.collar_input

theorem minimum_energy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Ground n,
      c*n ≤ energy x.val - (n:ℝ)^2 + Triangle.constant*n*√(n:ℝ) ∧
      energy x.val - (n:ℝ)^2 + Triangle.constant*n*√(n:ℝ) ≤ C*n := by
  obtain ⟨c,C,pos,ev⟩ := all_rates.1.1.1
  refine ⟨c,max c C,pos,pos.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ev] with n b
  exact fun x => ⟨(b x).1,(b x).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem fixed_tolerance :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → η ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
        1 < h n * (min (K n x η) (geodesicCount n x η) : ℝ) ∧
        h n * (max (K n x η) (geodesicCount n x η) : ℝ) ≤ B :=
  all_rates.1.2.1

theorem vanishing_tolerance (η : ℕ → ℝ) (positive : ∀ n, 0 < η n)
    (limit : Tendsto η atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Ground n,
      M < h n * (min (K n x (η n)) (geodesicCount n x (η n)) : ℝ) ∧
      M < h n * ((exceptionsFor n x (η n)).card : ℝ) := by
  have rates := all_rates.1
  have s : Shrinks η := ⟨positive,limit⟩
  filter_upwards [rates.2.2.1 η s M,rates.2.2.2.2.2 η s M] with n a b
  exact fun x => ⟨a x,b x⟩

theorem simultaneous_test :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
        1 < h n * ((exceptionsFor n x ε).card : ℝ) ∧
        h n * ((exceptionsFor n x ε).card : ℝ) ≤ B :=
  all_rates.1.2.2.2.2.1

theorem schedule : Schedule := all_rates.2

end Thomson.Email.Verified

#print axioms Thomson.Email.Verified.all_rates
#print axioms Thomson.Email.Verified.minimum_energy
#print axioms Thomson.Email.Verified.fixed_tolerance
#print axioms Thomson.Email.Verified.vanishing_tolerance
#print axioms Thomson.Email.Verified.simultaneous_test
#print axioms Thomson.Email.Verified.schedule
#check Thomson.Email.Verified.minimum_energy
#check Thomson.Email.Verified.fixed_tolerance
#check Thomson.Email.Verified.vanishing_tolerance

