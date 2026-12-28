module

public import Addition
public import CapLimit
public import CapLip

@[expose] public section

/-!
# Cap convolution on a spherical harmonic family

These estimates concern the actual integrals against the probability law
on the round sphere. They use the addition identity and orthonormality in
Modes. All finite collections of indices are allowed.
-/

noncomputable section
namespace Thomson.Spherical
open MeasureTheory Real Set Legendre RoundCenter
attribute [local instance] sphMeas sphBor

namespace Modes
variable {ι : Type} [DecidableEq ι] (A : Modes ι)

/-- The cap average acts diagonally. In particular no factor for
renormalizing the area of the cap is present. -/
theorem average (α : ℝ) (i : ι) (z : Center) :
    CapLip.average α (A.Y i) z = Legendre.cap (A.degree i) α * A.Y i z := by
  have hz : Continuous (fun x => L (A.degree i) (height z x)) :=
    (continuous_L _).comp (height_cont _)
  have hc : Continuous (fun x => A.Y i z * L (A.degree i) (height z x)) :=
    continuous_const.mul hz
  have h := moments_slice ((A.cont i).sub hc) (A.vanish i z) (cos α)
  have h₁ : Integrable (A.Y i) (round.restrict (slice z (cos α))) :=
    integrable (A.cont i)
  have h₂ := integrable (μ := round.restrict (slice z (cos α))) hc
  change (∫ x in slice z (cos α), A.Y i x - A.Y i z * L (A.degree i) (height z x) ∂round)
      = 0 at h
  rw [integral_sub h₁ h₂, integral_const_mul, integral_L, sub_eq_zero, mul_comm (A.Y i z)] at h
  exact h

/-- Fubini transfers the cap kernel onto a single mode. -/
theorem coefficient (α : ℝ) {b : Center → ℝ} (ib : Integrable b round) (i : ι) :
    (∫ x, CapLip.average α b x * A.Y i x ∂round) =
      Legendre.cap (A.degree i) α * ∫ x, b x * A.Y i x ∂round := by
  rw [CapLip.pairing α ib (integrable (A.cont i))]
  simp_rw [A.average α i, mul_left_comm _ (Legendre.cap (A.degree i) α)]
  exact integral_const_mul _ _

/-- Squared H^(3/2) bound for any finite set of modes, including degree zero. -/
theorem sobolev {α : ℝ} (ha : 0 < α) (hs : α ≤ 1/10) {b : Center → ℝ}
    (hb : Measurable b) (bound : ∀ z, |b z| ≤ 1) (s : Finset ι) :
    (∑ i ∈ s, Legendre.weight (A.degree i) *
      (∫ x, CapLip.average α b x * A.Y i x ∂round)^2) ≤ 48*α := by
  have ib := CapLip.integrable_weight hb bound
  have angle : α ∈ Legendre.domain := ⟨ha, by linarith [Real.pi_gt_three]⟩
  calc
    _ ≤ 48 * α * ∑ i ∈ s, (∫ x, b x * A.Y i x ∂round)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [A.coefficient α ib i, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cap_bound (A.degree i) angle) (sq_nonneg _)
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (A.bessel hb bound s)

/-- Nonnegative spherical Laplace eigenvalue at degree j. -/
def eigen (j : ℕ) := (j : ℝ) * (j+1)

theorem low_scalar {r : ℝ} (hr : 0 < r) (small : r ≤ 1) {j : ℕ}
    (hj : (j : ℝ) ≤ 1/r) :
    eigen j ^ 2 ≤ (2/r) * Legendre.weight j := by
  have hj' : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have he : 0 ≤ eigen j := by unfold eigen; positivity
  have root : √(1 + eigen j) ≤ (j : ℝ)+1 := by
    rw [Real.sqrt_le_iff]
    unfold eigen
    constructor <;> nlinarith
  have lim : (j : ℝ)+1 ≤ 2/r := by
    rw [le_div_iff₀ hr]
    linarith only [(le_div_iff₀ hr).mp hj, small]
  have hw : 0 ≤ Legendre.weight j := by unfold Legendre.weight; positivity
  calc
    _ ≤ (1 + eigen j)^2 := by nlinarith
    _ = √(1 + eigen j) * Legendre.weight j := by
      change _ = √(1 + eigen j) * ((1 + eigen j) * √(1 + eigen j))
      rw [mul_left_comm, Real.mul_self_sqrt (by positivity), sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right (root.trans lim) hw

theorem high_scalar {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : 1/r < (j : ℝ)) :
    eigen j ≤ r * Legendre.weight j := by
  have hj' : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have root : (j : ℝ) ≤ √(1 + eigen j) := by
    apply Real.le_sqrt_of_sq_le
    unfold eigen
    nlinarith
  have one : 1 ≤ r * √(1 + eigen j) := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (hj.le.trans root)
  have he : 0 ≤ eigen j := by unfold eigen; positivity
  calc
    _ ≤ 1 + eigen j := le_add_of_nonneg_left zero_le_one
    _ ≤ (r * √(1 + eigen j)) * (1 + eigen j) :=
      le_mul_of_one_le_left (by positivity) one
    _ = _ := by
      change _ = r * ((1 + eigen j) * √(1 + eigen j))
      ring

/-- The spectral term of one averaged coefficient, with arbitrary weight. -/
def term (α : ℝ) (b : Center → ℝ) (w : ℕ → ℝ) (i : ι) :=
  w (A.degree i) * (∫ x, CapLip.average α b x * A.Y i x ∂round)^2

/-- Pass from arbitrary finite sums to the series over the entire supplied
family. No enumeration or prior summability of the averaged coefficients
is required. -/
theorem sobolev_series {α : ℝ} (ha : 0 < α) (hs : α ≤ 1/10) {b : Center → ℝ}
    (hb : Measurable b) (bound : ∀ z, |b z| ≤ 1) :
    Summable (A.term α b (fun j => Legendre.weight j)) ∧
      (∑' i, A.term α b (fun j => Legendre.weight j) i) ≤ 48*α := by
  have hn : 0 ≤ A.term α b (fun j => Legendre.weight j) := by
    intro i
    change 0 ≤ A.term α b (fun j => Legendre.weight j) i
    unfold term Legendre.weight
    positivity
  have h := A.sobolev ha hs hb bound
  exact ⟨summable_of_sum_le hn h, Real.tsum_le_of_sum_le hn h⟩

/-- Generic domination of a finite spectral sum by the proven cap energy. -/
theorem weighted {α : ℝ} (ha : 0 < α) (hs : α ≤ 1/10) {b : Center → ℝ}
    (hb : Measurable b) (bound : ∀ z, |b z| ≤ 1) (s : Finset ι)
    (w : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ i ∈ s, w (A.degree i) ≤ C * Legendre.weight (A.degree i)) :
    (∑ i ∈ s, A.term α b w i) ≤ C * (48*α) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (A.sobolev ha hs hb bound s) hc)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)

/-- Low-frequency squared Laplacian estimate. This also bounds the Hessian
weight by the integrated Bochner identity on the round unit sphere. -/
theorem low_laplacian {α r : ℝ} (ha : 0 < α) (hs : α ≤ 1/10) {b : Center → ℝ}
    (hb : Measurable b) (bound : ∀ z, |b z| ≤ 1) (hr : 0 < r) (small : r ≤ 1)
    (s : Finset ι) (low : ∀ i ∈ s, A.degree i ≤ ⌊1/r⌋₊) :
    (∑ i ∈ s, A.term α b (fun j => eigen j ^ 2) i) ≤ 96*α/r := by
  have h := A.weighted ha hs hb bound s (fun j => eigen j ^ 2)
    (by positivity : 0 ≤ 2/r) (fun i hi =>
      low_scalar hr small ((Nat.le_floor_iff (by positivity)).mp (low i hi)))
  exact h.trans_eq (by ring)

/-- The two exact spectral weights for the squared Hessian and gradient
are λ(λ-1) and λ respectively. The cutoff matches floor(1/r) in the draft. -/
theorem split {α r : ℝ} (ha : 0 < α) (hs : α ≤ 1/10) {b : Center → ℝ}
    (hb : Measurable b) (bound : ∀ z, |b z| ≤ 1) (hr : 0 < r) (small : r ≤ 1)
    (s : Finset ι) :
    (∑ i ∈ s.filter (fun i => A.degree i ≤ ⌊1/r⌋₊),
      A.term α b (fun j => eigen j * (eigen j - 1)) i) ≤ 96*α/r ∧
    (∑ i ∈ s.filter (fun i => ⌊1/r⌋₊ < A.degree i),
      A.term α b eigen i) ≤ 48*α*r := by
  constructor
  · apply le_trans _ (A.low_laplacian ha hs hb bound hr small
      (s.filter (fun i => A.degree i ≤ ⌊1/r⌋₊)) (fun _ hi => (Finset.mem_filter.mp hi).2))
    apply Finset.sum_le_sum
    intro i _
    have he : 0 ≤ eigen (A.degree i) := by unfold eigen; positivity
    unfold term
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · have h := A.weighted ha hs hb bound (s.filter (fun i => ⌊1/r⌋₊ < A.degree i))
      eigen hr.le (fun i hi =>
        high_scalar hr ((Nat.floor_lt (by positivity)).mp (Finset.mem_filter.mp hi).2))
    exact h.trans_eq (by ring)

end Modes
end Thomson.Spherical
