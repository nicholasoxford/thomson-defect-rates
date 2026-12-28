-- Includes definitions from Dave Goel, 2026, Apache-2.0. See NOTICE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Defect rates and the Coulomb energy remainder on the sphere

Nicholas Oxford, with extensive mathematical and formalization assistance from
OpenAI's ChatGPT. These are the six specifications for Comparator. The proofs
are in the separate Solution import graph. No mathematical definition has an
unspecified value. All sums use ordered pairs and the diagonal contributes zero.
-/

@[expose] public section
noncomputable section
open Filter Topology Real MeasureTheory
open scoped ENNReal

namespace DefectRates

namespace SphericalCrystallization

/- The intrinsic metric from Goel v3. All four declarations retain his definitions. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
def IsPathIn {m : ℕ} (M : Set (Euc m)) (x y : Euc m) (γ : ℝ → Euc m) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) M ∧ γ 0 = x ∧ γ 1 = y
noncomputable def geodesicDist {m : ℕ} (M : Set (Euc m)) (x y : Euc m) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → Euc m) (_ : IsPathIn M x y γ), eVariationOn γ (Set.Icc 0 1)
def unitSphere (d : ℕ) : Set (Euc (d + 1)) :=
  Metric.sphere (0 : Euc (d + 1)) 1

end SphericalCrystallization

namespace Thomson

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Config (n : ℕ) := Fin n → Point

def Feasible {n : ℕ} (x : Config n) : Prop :=
  Function.Injective x ∧ ∀ i, ‖x i‖ = 1

def energy {n : ℕ} (x : Config n) : ℝ :=
  ∑ i, ∑ j, (dist (x i) (x j))⁻¹

def Minimizes {n : ℕ} (x : Config n) : Prop :=
  Feasible x ∧ ∀ y : Config n, Feasible y → energy x ≤ energy y

abbrev Ground (n : ℕ) := { x : Config n // Minimizes x }

/- The triangular coefficient uses an origin-deleted sum. -/
abbrev Competitor.Planar.Index := ℤ × ℤ

namespace Triangle
def theta (t : ℝ) := ∑' i : Competitor.Planar.Index, if i = (0,0) then (0:ℝ) else
  Real.exp (-Real.pi * t * (2 / Real.sqrt 3) * ((i.1:ℝ)^2 + i.1*i.2 + (i.2:ℝ)^2))

def constant : ℝ := (2 - ∫ t in Set.Ioi (1:ℝ), theta t / Real.sqrt t) / Real.sqrt Real.pi
end Triangle

/- Separate tests impose tangent-plane cyclic order. The cutoff ball is closed. -/
def h (n : ℕ) : ℝ := (√(n : ℝ))⁻¹

def spacing (n : ℕ) : ℝ := √(8 * π / √3) * h n
def arc (p q : Point) : ℝ := 2 * Real.arcsin (dist p q / 2)

variable {n : ℕ}
def Cyclic (p : Point) (y : Fin 6 → Point) : Prop :=
  ∃ (u v : Point) (θ r z : Fin 6 → ℝ),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧ inner ℝ p u = 0 ∧ inner ℝ p v = 0 ∧
    StrictMono θ ∧ θ 5 < θ 0 + 2 * π ∧
    ∀ j, 0 < r j ∧ y j = z j • p + r j • (cos (θ j) • u + sin (θ j) • v)
def Hexagon (x : Config n) (η : ℝ) (i : Fin n) : Prop :=
  ∃ y : Fin 6 → Fin n, Function.Injective y ∧ Cyclic (x i) (x ∘ y) ∧
    (∀ k, (k ≠ i ∧ dist (x i) (x k) ≤ (11 / 10) * spacing n) ↔ ∃ j, y j = k) ∧
    ∀ j, |dist (x i) (x (y j)) - spacing n| ≤ η * spacing n ∧
      |dist (x (y j)) (x (y (j + 1))) - spacing n| ≤ η * spacing n
open Classical in
def failure (p : Fin n → Prop) (i : Fin n) : Bool := decide (¬ p i)
def exceptions (p : Fin n → Prop) : ℕ :=
  ((List.finRange n).filter (failure p)).length
def K (n : ℕ) (x : Ground n) (η : ℝ) : ℕ := exceptions (Hexagon x.val η)
def failedSites (p : Fin n → Prop) : Finset (Fin n) :=
  ((List.finRange n).filter (failure p)).toFinset

namespace Email
def Geodesic {n : ℕ} (x : Config n) (η : ℝ) (i : Fin n) : Prop :=
  ∃ y : Fin 6 → Fin n, Function.Injective y ∧ Cyclic (x i) (x ∘ y) ∧
    (∀ k, (k ≠ i ∧ arc (x i) (x k) ≤ (11 / 10) * spacing n) ↔ ∃ j, y j = k) ∧
    ∀ j, |arc (x i) (x (y j)) - spacing n| ≤ η * spacing n ∧
      |arc (x (y j)) (x (y (j+1))) - spacing n| ≤ η * spacing n
def geodesicCount (n : ℕ) (x : Ground n) (η : ℝ) := exceptions (Geodesic x.val η)
end Email

/- The shared test uses the same six labels in both metrics. -/
abbrev ExtendedDistance := Point → Point → ENNReal

def chord : ExtendedDistance := fun p q => ENNReal.ofReal ‖p-q‖

def publishedSpacing (n : ℕ) := √(8 * π / (√3 * (n : ℝ)))
def metricTest (ρ : ExtendedDistance) (x : Config n) (σ ε : ℝ)
    (i : Fin n) (y : Fin 6 → Fin n) : Prop :=
  (∀ j, ρ (x i) (x j) ≤ ENNReal.ofReal (11/10*σ) ↔ j = i ∨ ∃ k, j = y k) ∧
  (∀ k, ρ (x i) (x (y k)) ∈
    Set.Icc (ENNReal.ofReal ((1-ε)*σ)) (ENNReal.ofReal ((1+ε)*σ))) ∧
  ∀ k, ρ (x (y k)) (x (y (k+1))) ∈
    Set.Icc (ENNReal.ofReal ((1-ε)*σ)) (ENNReal.ofReal ((1+ε)*σ))

def both (intrinsic : ExtendedDistance) (x : Config n) (ε : ℝ) (i : Fin n) : Prop :=
  ∃ y : Fin 6 → Fin n, Function.Injective y ∧ (∀ k, y k ≠ i) ∧
    ∀ ρ ∈ ({intrinsic, chord} : Set ExtendedDistance),
      metricTest ρ x (publishedSpacing n) ε i y

namespace Trade
abbrev SCdist : ExtendedDistance :=
  SphericalCrystallization.geodesicDist (SphericalCrystallization.unitSphere 2)
end Trade

namespace Email
open Trade
def exceptionsFor (n : ℕ) (x : Ground n) (ε : ℝ) :=
  failedSites (both SCdist x.val ε)
end Email
end Thomson

namespace Thomson.Audit
open Filter Topology Real
open scoped ENNReal

/-- Global minimizers exist for every population size. -/
theorem minimizers_exist : ∀ n : ℕ, Nonempty (Ground n) := by
  sorry

/-- The remainder is bounded above and below by positive multiples of n. -/
theorem ordered_energy :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Ground n,
      c*n ≤ energy x.val - (n:ℝ)^2 + Triangle.constant*n*√(n:ℝ) ∧
      energy x.val - (n:ℝ)^2 + Triangle.constant*n*√(n:ℝ) ≤ C*n := by
  sorry

/-- Small fixed tolerance gives order square root of n for each cyclic count. -/
theorem fixed :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → η ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
        1 < (√(n:ℝ))⁻¹ * (min (K n x η) (Email.geodesicCount n x η) : ℝ) ∧
        (√(n:ℝ))⁻¹ * (max (K n x η) (Email.geodesicCount n x η) : ℝ) ≤ B := by
  sorry

/-- The same order holds for the simultaneous metric test. -/
theorem fixed_shared :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
        1 < (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x ε).card : ℝ) ∧
        (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x ε).card : ℝ) ≤ B := by
  sorry

/-- For every positive tolerance sequence tending to zero, all three ratios diverge uniformly over minimizers. -/
theorem shrinking (η : ℕ → ℝ) (pos : ∀ n, 0 < η n)
    (lim : Tendsto η atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Ground n,
      M < (√(n:ℝ))⁻¹ * (min (K n x (η n)) (Email.geodesicCount n x (η n)) : ℝ) ∧
      M < (√(n:ℝ))⁻¹ * ((Email.exceptionsFor n x (η n)).card : ℝ) := by
  sorry

/-- For any sequence of minimizers, the same exceptional sets must satisfy both the witness conditions and the eventual allowance. -/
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
    Tendsto (fun n => b n / √(n:ℝ)) atTop atTop := by
  sorry

end Thomson.Audit
end DefectRates
