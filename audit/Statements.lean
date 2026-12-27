import ThomsonConclusion

/- A downstream client. No proof in the preserved archive imports this file.
   The projections below force the types used in the public summary. -/
namespace Thomson.Audit
open Filter Topology Real
open scoped ENNReal

theorem minimizers_exist : ∀ n : ℕ, Nonempty (Ground n) := ground_nonempty

-- Check the quantifier over all competitors, including competitors outside the
-- subtype of minimizers. Here x and y are maps into Euclidean three-space.
example (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Minimizes x ↔ (Function.Injective x ∧ ∀ i, ‖x i‖ = 1) ∧
      ∀ y : Fin n → EuclideanSpace ℝ (Fin 3),
        (Function.Injective y ∧ ∀ i, ‖y i‖ = 1) →
        (∑ i, ∑ j, (dist (x i) (x j))⁻¹) ≤ ∑ i, ∑ j, (dist (y i) (y j))⁻¹ :=
  Iff.rfl

theorem ordered_energy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Ground n,
      c*n ≤ energy x.val - (n:ℝ)^2 + Triangle.constant*n*√(n:ℝ) ∧
      energy x.val - (n:ℝ)^2 + Triangle.constant*n*√(n:ℝ) ≤ C*n :=
  Email.Verified.minimum_energy

theorem fixed :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → η ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
        1 < (√(n:ℝ))⁻¹ * (min (K n x η) (Email.geodesicCount n x η) : ℝ) ∧
        (√(n:ℝ))⁻¹ * (max (K n x η) (Email.geodesicCount n x η) : ℝ) ≤ B :=
  Email.Verified.fixed_tolerance

theorem fixed_shared :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
        1 < (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x ε).card : ℝ) ∧
        (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x ε).card : ℝ) ≤ B :=
  Email.Verified.simultaneous_test

theorem shrinking (η : ℕ → ℝ) (pos : ∀ n, 0 < η n)
    (lim : Tendsto η atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Ground n,
      M < (√(n:ℝ))⁻¹ * (min (K n x (η n)) (Email.geodesicCount n x (η n)) : ℝ) ∧
      M < (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x (η n)).card : ℝ) :=
  Email.Verified.vanishing_tolerance η pos lim M

-- The upstream predicate itself, with the spacing from Corollary 1.2.
theorem goel_interface
    (X : ∀ n, SphericalCrystallization.Config (SphericalCrystallization.unitSphere 2) n) :
    SphericalCrystallization.IsAsymptoticallyHexagonalOn
      (SphericalCrystallization.unitSphere 2) (fun n => √(8 * π / (√3 * (n:ℝ)))) X ↔
    ∃ (ε : ℕ → ℝ) (E : ∀ n, Finset (Fin n)), Trade.Witness X ε E :=
  Iff.rfl

-- Unpack the existential clause in Goel's definition, holding ε and E fixed
-- while adding a bound on the very same exceptional sets. No sign hypothesis on ε.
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
  Email.Verified.all_rates.1.2.2.2.1 x b

end Thomson.Audit

#print axioms Thomson.Audit.minimizers_exist
#print axioms Thomson.Audit.ordered_energy
#print axioms Thomson.Audit.fixed
#print axioms Thomson.Audit.fixed_shared
#print axioms Thomson.Audit.shrinking
#print axioms Thomson.Audit.goel_interface
#print axioms Thomson.Audit.shared_budget
#print axioms Thomson.Trade.energy_one
#print axioms Thomson.Trade.optimal_sequence
#print axioms Thomson.Trade.witness_iff
#print axioms Thomson.Triangle.summable
#print axioms Thomson.Triangle.integrable
#print axioms Thomson.Triangle.constant_gt_one
#print axioms Thomson.spacing_eq
