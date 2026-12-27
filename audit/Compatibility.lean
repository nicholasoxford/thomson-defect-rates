import ThomsonConclusion

/- A test against Goel's original configuration type in both directions.
   The exponent is fixed to one, so the other IsOptimalSequence alternatives
   do not enter the comparison. -/
namespace Thomson.Audit
open SphericalCrystallization Filter Real

theorem coulomb_minimizer_iff {n : ℕ}
    (x : SphericalCrystallization.Config (unitSphere 2) n) :
    Minimizes x.val ↔
      ∀ y : SphericalCrystallization.Config (unitSphere 2) n,
        rieszEnergy 1 x.val ≤ rieszEnergy 1 y.val := by
  constructor
  · intro h y
    rw [Trade.energy_one, Trade.energy_one]
    apply h.2 y.val
    exact ⟨y.property.2, fun i => by
      simpa [unitSphere, Metric.mem_sphere] using y.property.1 i⟩
  · intro h
    refine ⟨⟨x.property.2, fun i => by
      simpa [unitSphere, Metric.mem_sphere] using x.property.1 i⟩, ?_⟩
    intro y hy
    let z : SphericalCrystallization.Config (unitSphere 2) n :=
      ⟨y, fun i => by simpa [unitSphere, Metric.mem_sphere] using hy.2 i, hy.1⟩
    have cmp := h z
    rw [Trade.energy_one, Trade.energy_one] at cmp
    exact cmp

/-- Goel's positive Riesz branch only imposes optimality for n ≥ 2.
For a smaller population every configuration has energy zero. -/
theorem lift_coulomb (X : ∀ n, SphericalCrystallization.Config (unitSphere 2) n)
    (optimal : ∀ n, 2 ≤ n → ∀ y : SphericalCrystallization.Config (unitSphere 2) n,
      rieszEnergy 1 (X n).val ≤ rieszEnergy 1 y.val) (n : ℕ) :
    Minimizes (X n).val := by
  apply (coulomb_minimizer_iff _).mpr
  by_cases hn : 2 ≤ n
  · exact optimal n hn
  have zero (z : Thomson.Config n) : energy z = 0 := by
    unfold energy
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [show j = i from Fin.ext (by omega)]
    simp
  intro y
  rw [Trade.energy_one, Trade.energy_one, zero, zero]

/-- The allowance criterion on the precise domain of Goel's Coulomb case.
The exceptional sets in the size bound are the very same sets in Witness.
See Trade.witness_iff for the definitional equality with Goel's predicate. -/
theorem goel_coulomb_budget (X : ∀ n, SphericalCrystallization.Config (unitSphere 2) n)
    (optimal : ∀ n, 2 ≤ n → ∀ y : SphericalCrystallization.Config (unitSphere 2) n,
      rieszEnergy 1 (X n).val ≤ rieszEnergy 1 y.val) (b : ℕ → ℝ) :
    (∃ ε E, Trade.Witness X ε E ∧ ∀ᶠ n in atTop, ((E n).card : ℝ) ≤ b n) ↔
    Tendsto (fun n => b n / √(n:ℝ)) atTop atTop :=
  Email.Verified.all_rates.1.2.2.2.1 (fun n => ⟨(X n).val, lift_coulomb X optimal n⟩) b

/-- An immediate obstruction to O(√n) exceptional sets, for every witness. -/
theorem goel_coulomb_growth (X : ∀ n, SphericalCrystallization.Config (unitSphere 2) n)
    (optimal : ∀ n, 2 ≤ n → ∀ y : SphericalCrystallization.Config (unitSphere 2) n,
      rieszEnergy 1 (X n).val ≤ rieszEnergy 1 y.val)
    (ε : ℕ → ℝ) (E : ∀ n, Finset (Fin n)) (w : Trade.Witness X ε E) :
    Tendsto (fun n => ((E n).card : ℝ) / √(n:ℝ)) atTop atTop :=
  (goel_coulomb_budget X optimal (fun n => ((E n).card : ℝ))).mp
    ⟨ε, E, w, Eventually.of_forall fun _ => le_rfl⟩

/-- The growth theorem has actual witnesses. The abstract allowance n already
suffices to obtain Goel's qualitative conclusion, including the o(n) fraction. -/
theorem goel_coulomb_hexagonal (X : ∀ n, SphericalCrystallization.Config (unitSphere 2) n)
    (optimal : ∀ n, 2 ≤ n → ∀ y : SphericalCrystallization.Config (unitSphere 2) n,
      rieszEnergy 1 (X n).val ≤ rieszEnergy 1 y.val) :
    IsAsymptoticallyHexagonalOn (unitSphere 2) publishedSpacing X := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ) / √(n:ℝ)) atTop atTop := by
    simp only [Real.div_sqrt]
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨ε, E, w, _⟩ := (goel_coulomb_budget X optimal (fun n => (n:ℝ))).mpr lim
  exact (Trade.witness_iff X).mpr ⟨ε, E, w⟩

end Thomson.Audit

#print axioms Thomson.Audit.coulomb_minimizer_iff
#print axioms Thomson.Audit.lift_coulomb
#print axioms Thomson.Audit.goel_coulomb_budget
#print axioms Thomson.Audit.goel_coulomb_growth
#print axioms Thomson.Audit.goel_coulomb_hexagonal
