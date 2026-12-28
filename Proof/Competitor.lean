module

public import CompetitorHex

@[expose] public section

/-!
# From a comparison with the planar lattice to the upper energy estimate

This is a conditional interface. The construction of the surface charts,
the planar Taylor bound and lattice constant, and the comparison of the
surface rows with the corresponding planar metrics are separate obligations.
-/

noncomputable section
namespace Thomson.Competitor
open Real MeasureTheory Filter
attribute [local instance] sphereMeas sphereBorel

/-- The planar input. The probability law μ represents a centered cell of
unit area. The unrestricted Taylor coefficients are not assumed isotropic.
The base value is stated as a convergent lattice series at the identity. -/
structure Planar.Input (C : ℝ) where
  μ : Measure Planar.Vec
  prob : IsProbabilityMeasure μ
  inv : μ.map Planar.rot = μ
  δ : ℝ
  B : ℝ
  w : Strain
  positive : 0 < δ
  nonneg : 0 ≤ B
  base : HasSum (fun i : Planar.Index =>
    Planar.term μ Strain.zero (Planar.site (√(2/√3)) i)) (-scale * C)
  taylor : ∀ g : Strain, g.norm2 ≤ δ →
    Planar.J μ (√(2/√3)) g ≤ Planar.J μ (√(2/√3)) Strain.zero + w.lin g + B*g.norm2

variable {n k : ℕ} {C D S M T : ℝ}

def Planar.Input.quad (P : Planar.Input C) := P.B + |P.w.tr|/4

theorem Planar.Input.quad_nonneg (P : Planar.Input C) : 0 ≤ P.quad :=
  add_nonneg P.nonneg (by positivity)

theorem Planar.Input.planar_bound (P : Planar.Input C) {g : Strain}
    (small : g.norm2 ≤ P.δ) (det : g.det = 1) :
    Planar.J P.μ (√(2/√3)) g ≤ -scale*C + P.quad*g.norm2 := by
  let := P.prob
  have h := Strain.cancel (Planar.J_rot P.inv (√(2/√3))) P.taylor small det
  have zero : Planar.J P.μ (√(2/√3)) Strain.zero = -scale*C := P.base.tsum_eq
  rw [zero] at h
  exact h

/-- Comparison at a single center. The metric perturbation has size
O(1/d), so its squared Frobenius norm is at most T/d². -/
def Compared (P : Planar.Input C) (q : Cells n k D S) (M T : ℝ) :=
  ∀ i, ∃ g : Strain, g.det = 1 ∧ g.norm2 ≤ P.δ ∧
    g.norm2 ≤ T / q.d (q.centers i)^2 ∧
    row n q.sites q.cell i ≤ Planar.J P.μ (√(2/√3)) g + M / q.d (q.centers i)^2

def Cells.rows (q : Cells n k D S) (P : Planar.Input C)
    (hm : 0 ≤ M) (ht : 0 ≤ T) (localRows : Compared P q M T) :
    Rows n k C D (M + P.quad*T) S where
  toCells := q
  bound_L := add_nonneg hm (mul_nonneg P.quad_nonneg ht)
  local_bound i := by
    obtain ⟨g,det,small,norm,cmp⟩ := localRows i
    have linear := mul_le_mul_of_nonneg_left norm P.quad_nonneg
    refine cmp.trans (le_trans
      (add_le_add_left (P.planar_bound small det) _) ?_)
    rw [add_div, mul_div_assoc]
    linarith only [linear]

theorem Cells.competitor (q : Cells n k D S) (P : Planar.Input C)
    (hm : 0 ≤ M) (ht : 0 ≤ T) (localRows : Compared P q M T) :
    ∃ y : Config n, Feasible y ∧ Kernel.remainder y C ≤ rate C D (M + P.quad*T) S * n :=
  (q.rows P hm ht localRows).competitor

/-- The constants are shared across populations. This supplies the first
conjunct in the eventual part of the transfer argument. -/
theorem eventual (P : Planar.Input C)
    (hm : 0 ≤ M) (ht : 0 ≤ T) (hs : 0 ≤ S)
    (charts : ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (q : Cells n k D S), Compared P q M T) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ n : ℕ in atTop,
      ∃ y : Config n, Feasible y ∧ Kernel.remainder y C ≤ G*n := by
  refine ⟨rate C D (M + P.quad*T) S, ?_, ?_⟩
  · have := scale_pos
    have := P.quad_nonneg
    unfold rate factor
    positivity
  filter_upwards [charts] with n data
  obtain ⟨k,q,cmp⟩ := data
  exact q.competitor P hm ht cmp

end Thomson.Competitor
