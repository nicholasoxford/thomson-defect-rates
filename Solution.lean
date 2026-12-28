module

public import RegistryDefinitions
public import Verified

/-!
# Defect rates and the Coulomb energy remainder on the sphere

Every proof below is the corresponding theorem from Verified.lean, applied
directly to the new statement. Lean checks the types by definitional
equality. No conversion lemma or implication is used.
-/
public section
namespace DefectRates
namespace Thomson.Audit
open Filter Topology Real
open scoped ENNReal

theorem minimizers_exist : ∀ n : ℕ, Nonempty (Ground n) :=
  _root_.Thomson.Audit.minimizers_exist

theorem ordered_energy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Ground n,
      c*n ≤ energy x.val - (n:ℝ)^2 + Triangle.constant*n*√(n:ℝ) ∧
      energy x.val - (n:ℝ)^2 + Triangle.constant*n*√(n:ℝ) ≤ C*n :=
  _root_.Thomson.Audit.ordered_energy

theorem fixed :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → η ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
        1 < (√(n:ℝ))⁻¹ * (min (K n x η) (Email.geodesicCount n x η) : ℝ) ∧
        (√(n:ℝ))⁻¹ * (max (K n x η) (Email.geodesicCount n x η) : ℝ) ≤ B :=
  _root_.Thomson.Audit.fixed

theorem fixed_shared :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
        1 < (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x ε).card : ℝ) ∧
        (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x ε).card : ℝ) ≤ B :=
  _root_.Thomson.Audit.fixed_shared

theorem shrinking (η : ℕ → ℝ) (pos : ∀ n, 0 < η n)
    (lim : Tendsto η atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Ground n,
      M < (√(n:ℝ))⁻¹ * (min (K n x (η n)) (Email.geodesicCount n x (η n)) : ℝ) ∧
      M < (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x (η n)).card : ℝ) :=
  _root_.Thomson.Audit.shrinking η pos lim M

theorem shared_budget (x : ∀ n, Ground n) (b : ℕ → ℝ) :
    (∃ (ε : ℕ → ℝ) (E : ∀ n, Finset (Fin n)),
      (Tendsto ε atTop (𝓝 0) ∧
       Tendsto (fun n => ((E n).card:ℝ) / (n:ℝ)) atTop (𝓝 0) ∧
       ∀ n i, i ∉ E n →
         ∃ y : Fin 6 → Fin n, Function.Injective y ∧ (∀ k, y k ≠ i) ∧
           ∀ ρ ∈ ({SphericalCrystallization.geodesicDist (SphericalCrystallization.unitSphere 2),
                    fun p q => ENNReal.ofReal ‖p-q‖} : Set (Point → Point → ℝ≥0∞)),
             (∀ j, ρ ((x n).val i) ((x n).val j) ≤ ENNReal.ofReal (11/10 * publishedSpacing n) ↔
               j = i ∨ ∃ k, j = y k) ∧
             (∀ k, ρ ((x n).val i) ((x n).val (y k)) ∈
               Set.Icc (ENNReal.ofReal ((1-ε n)*publishedSpacing n))
                       (ENNReal.ofReal ((1+ε n)*publishedSpacing n))) ∧
             ∀ k, ρ ((x n).val (y k)) ((x n).val (y (k+1))) ∈
               Set.Icc (ENNReal.ofReal ((1-ε n)*publishedSpacing n))
                       (ENNReal.ofReal ((1+ε n)*publishedSpacing n))) ∧
      ∀ᶠ n in atTop, ((E n).card:ℝ) ≤ b n) ↔
    Tendsto (fun n => b n / √(n:ℝ)) atTop atTop :=
  _root_.Thomson.Audit.shared_budget x b

end Thomson.Audit
end DefectRates
