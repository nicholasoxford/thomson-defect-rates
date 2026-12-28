module

public import GaussCore
public import JetCauchy
public import TriangleTheta

@[expose] public section

/-! Parameter u is the positive square root of the Gaussian parameter α.
D(u,r) is the rescaled transformed minorant minus the direct minorant.
The atomic margins and the construction of D are open inputs. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set Filter Topology

def perturb (D : ℝ → ℝ → ℝ) (r : ℝ) :=
  (1/√π) * ∫ u in Ioi (1:ℝ), D u r

def gaussian (u r : ℝ) := exp (-(u^2*r^2/4))

def perWave (D : ℝ → ℝ → ℝ) (u r : ℝ) := gaussian u r + D u r

def SpatialData (D : ℝ → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry D) ∧
  ∃ (M : ℝ → ℝ) (c : ℝ), 0 < c ∧ IntegrableOn M (Ioi (1:ℝ)) ∧
    ∀ u : ℝ, 1 < u → ∀ r : ℝ, 0 ≤ r → |D u r| ≤ M u * exp (-(c*r^2))

def HolomorphicData (D : ℝ → ℝ → ℝ) : Prop :=
  ∃ (F : ℝ → ℂ → ℂ) (M : ℝ → ℝ) (c : ℝ), 0 < c ∧ IntegrableOn M (Ioi (1:ℝ)) ∧
    (∀ z, Measurable (fun u => F u z)) ∧
    (∀ u, 1 < u → Differentiable ℂ (F u)) ∧
    ∀ᶠ r : ℝ in atTop, ∀ u : ℝ, 1 < u → (F u r).re = D u r ∧
      ∀ z ∈ Metric.closedBall (r:ℂ) 2, ‖F u z‖ ≤ M u * exp (-(c*r^2))

structure AtomicProfile where
  D : ℝ → ℝ → ℝ
  spatial : SpatialData D
  complexData : HolomorphicData D
  eigen : ∀ u : ℝ, 1 < u → ∀ s : ℝ, 0 ≤ s → hankel (D u) s = -2 * D u (2*s)
  zero : ∀ u : ℝ, 1 < u → D u 0 = Triangle.theta (u^2)
  positive : ∀ u : ℝ, 1 < u → ∀ r : ℝ, 0 < r → 0 ≤ perWave D u r
  margin : ∃ k : ℝ, 0 < k ∧ ∀ u ∈ Ioc (1:ℝ) (√2), ∀ r : ℝ, 0 < r → r ≤ 6.4 →
    let v := (r/LocalGap.spacing)^2
    (v ≤ 1 → k*0.032*(v-1)^2 ≤ perWave D u r) ∧
    (1 ≤ v → v ≤ 2 → k*0.007*(v-1)^2 ≤ perWave D u r) ∧
    (2 ≤ v → v ≤ 3 → k*0.00024*(v-3)^2 ≤ perWave D u r)

def AtomicProfile.deficiency (A : AtomicProfile) (r : ℝ) := core r + perturb A.D r

end Thomson.Email
