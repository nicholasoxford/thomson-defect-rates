module

public import ChargedTest
public import CapEnergy

@[expose] public section

/-! A numerical obstruction to approximating integer curvature by low-cost modes. -/
noncomputable section
namespace Thomson.Spherical
open MeasureTheory Real Set Legendre RoundCenter Filter Topology
attribute [local instance] sphMeas sphBor

open Charge

namespace Modes
variable {ι : Type} [DecidableEq ι] (A : Modes ι)

def cost (s : Finset ι) (v : ι → ℝ) :=
  ∑ i ∈ s, Legendre.weight (A.degree i) * (v i)^2

def approx (s : Finset ι) (v : ι → ℝ) (f : Center → ℝ) :=
  ∑ i ∈ s, Legendre.weight (A.degree i) * v i * (∫ x, f x * A.Y i x ∂round)

theorem cross (s : Finset ι) (v : ι → ℝ) {α : ℝ} (ha : 0 < α)
    (hs : α ≤ 1/10) {b : Center → ℝ} (hb : Measurable b) (bd : ∀ z, |b z| ≤ 1) :
    192 * α * A.approx s v (CapLip.average α b) ≤
    48 * α^3 + 9216 * A.cost s v := by
  let u (i : ι) := ∫ x, CapLip.average α b x * A.Y i x ∂round
  let w (i : ι) := Legendre.weight (A.degree i)
  have pos (i : ι) : 0 ≤ w i := by unfold w Legendre.weight; positivity
  have main (i : ι) (_ : i ∈ s) :
      192*α*(w i*v i*u i) ≤ α^2*(w i*(u i)^2) + 9216*(w i*(v i)^2) := by
    linarith only [mul_nonneg (pos i) (sq_nonneg (α*u i-96*v i))]
  have sum := Finset.sum_le_sum main
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at sum
  have e : (∑ i ∈ s, w i * u i^2) ≤ 48*α := A.sobolev ha hs hb bd s
  exact sum.trans (add_le_add_left
    ((mul_le_mul_of_nonneg_left e (sq_nonneg α)).trans_eq (by ring)) _)


/-- A residual tested against Lipschitz functions must be large unless the
weighted spectral cost is large. The condition on the left of the implication
is an approximation hypothesis, distinct from a claim of existence. -/
theorem obstruction {J : Type} {s : Finset J} (p : J → Center) (k : J → ℤ)
    {w α : ℝ} (hw : 0 < w) (wa : w ≤ α) (hs : α ≤ 1/10)
    (few : (s.card : ℝ) * (2 * α * w) ≤ 1/2)
    (t : Finset ι) (v : ι → ℝ) {τ : ℝ}
    (err : ∀ f : Center → ℝ, LipschitzWith ⟨α, hw.le.trans wa⟩ f →
      |(∫ x, f x * density s p k w x ∂round) - A.approx t v f| ≤ α*τ) :
    α^3 ≤ 192 * A.cost t v + 4 * α^2 * τ := by
  obtain ⟨b,hb,bd,hl,lower⟩ := charge_test (p := p) k hw wa hs few
  have ha := hw.trans_le wa
  have up := A.cross t v ha hs hb bd
  have res := (abs_le.mp (err _ hl)).2
  linarith only [up, mul_le_mul_of_nonneg_left lower ha.le, mul_le_mul_of_nonneg_left res ha.le]

end Modes
end Thomson.Spherical
