module

public import HeightLaw

@[expose] public section

/-!
# Reproduction and finite Bessel bounds from a spherical addition formula

The measure is the probability measure on the unit sphere. No completeness
of the orthonormal system, and no limit of finite harmonic sums, is assumed.
-/

noncomputable section
namespace Thomson.Spherical
open MeasureTheory Real Set Legendre RoundCenter
local instance additionMeas : MeasurableSpace Center := borel Center
local instance additionBorel : BorelSpace Center := ⟨rfl⟩

/-- A continuous real orthonormal family grouped by harmonic degree, with
the addition formula in probability-area normalization. -/
structure Modes (ι : Type) [DecidableEq ι] where
  Y : ι → Center → ℝ
  degree : ι → ℕ
  level : ℕ → Finset ι
  mem : ∀ i j, i ∈ level j ↔ degree i = j
  cont : ∀ i, Continuous (Y i)
  orth : ∀ i k, (∫ x, Y i x * Y k x ∂round) = if i = k then 1 else 0
  addition : ∀ (n : ℕ) (z x : Center),
    (∑ i ∈ level n, Y i z * Y i x) = (2*(n:ℝ)+1) * L n (height z x)

namespace Modes
variable {ι : Type} [DecidableEq ι] (A : Modes ι)

/-- A finite linear combination with real coefficients. -/
def combination (s : Finset ι) (c : ι → ℝ) (x : Center) := ∑ i ∈ s, c i * A.Y i x

theorem continuous_combination (s : Finset ι) (c : ι → ℝ) :
    Continuous (A.combination s c) :=
  continuous_finsetSum s fun i _ => continuous_const.mul (A.cont i)

theorem integral_combination (s : Finset ι) (c : ι → ℝ) (g : Center → ℝ)
    (hg : ∀ i, Integrable (fun x => A.Y i x * g x) round) :
    (∫ x, A.combination s c x * g x ∂round) =
      ∑ i ∈ s, c i * ∫ x, A.Y i x * g x ∂round := by
  simp only [combination, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum s (fun i _ => (hg i).const_mul (c i))]
  simp only [integral_const_mul]

theorem combination_mode (s : Finset ι) (c : ι → ℝ) (i : ι) :
    (∫ x, A.combination s c x * A.Y i x ∂round) =
      if i ∈ s then c i else 0 := by
  rw [A.integral_combination s c (A.Y i)
    (fun j => integrable ((A.cont j).mul (A.cont i)))]
  simp only [A.orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

theorem kernel_test (z : Center) (n : ℕ) (g : Center → ℝ) (hg : Continuous g) :
    (2*(n:ℝ)+1) * (∫ x, L n (height z x) * g x ∂round) =
      ∑ i ∈ A.level n, A.Y i z * ∫ x, A.Y i x * g x ∂round := by
  have eq := A.integral_combination (A.level n) (fun i => A.Y i z) g
    (fun j => integrable ((A.cont j).mul hg))
  simpa only [combination, A.addition, mul_assoc, integral_const_mul] using eq

theorem kernel_mode (i : ι) (z : Center) (n : ℕ) :
    (2*(n:ℝ)+1) * (∫ x, L n (height z x) * A.Y i x ∂round) =
      if A.degree i = n then A.Y i z else 0 := by
  have eq := A.combination_mode (A.level n) (fun j => A.Y j z) i
  simpa only [combination, A.addition, mul_assoc, integral_const_mul, A.mem] using eq

private theorem swap (u v : Center → ℝ) :
    (∫ x, u x * v x ∂round) = ∫ x, v x * u x ∂round := by
  simp_rw [mul_comm (u _)]

include A in
/-- Orthogonality of the two zonal profiles at a common pole. -/
theorem kernel_kernel (z : Center) (n k : ℕ) :
    (2*(n:ℝ)+1) * (∫ x, L n (height z x) * L k (height z x) ∂round) =
      if k = n then 1 else 0 := by
  have hc : Continuous (fun x => L n (height z x)) := (continuous_L n).comp (height_cont z)
  have hk := A.kernel_test z k (fun x => L n (height z x)) hc
  apply mul_left_cancel₀ (show (2*(k:ℝ)+1) ≠ 0 by positivity)
  rw [mul_left_comm]
  rw [swap (fun x => L n (height z x)) (fun x => L k (height z x)), hk, Finset.mul_sum]
  calc
    _ = ∑ j ∈ A.level k, if k = n then A.Y j z * A.Y j z else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_left_comm]
      rw [swap (A.Y j) (fun x => L n (height z x))]
      rw [A.kernel_mode, (A.mem j k).mp hj, mul_ite, mul_zero]
    _ = _ := by
      by_cases eq : k = n
      · simp only [eq, ite_true, A.addition, height_self, L_one, mul_one]
      · simp [eq]

theorem vanish (i : ι) (z : Center) (n : ℕ) :
    (∫ x, L n (height z x) * (A.Y i x - A.Y i z * L (A.degree i) (height z x)) ∂round) = 0 := by
  have hn : Continuous (fun x => L n (height z x)) := (continuous_L n).comp (height_cont z)
  have hk : Continuous (fun x => L (A.degree i) (height z x)) :=
    (continuous_L _).comp (height_cont z)
  have h1 : Integrable (fun x => L n (height z x) * A.Y i x) round :=
    integrable (hn.mul (A.cont i))
  have h2 : Integrable (fun x => A.Y i z * (L n (height z x) *
      L (A.degree i) (height z x))) round :=
    (integrable (μ := round) (hn.mul hk)).const_mul (A.Y i z)
  simp only [mul_sub, mul_left_comm (L n _) (A.Y i z)]
  rw [integral_sub h1 h2, integral_const_mul]
  apply mul_left_cancel₀ (show (2*(n:ℝ)+1) ≠ 0 by positivity)
  rw [mul_zero, mul_sub, A.kernel_mode, mul_left_comm, A.kernel_kernel]
  split <;> simp


/-- The squared norm of a finite synthesis is the sum of the coefficient
squares. Only pairwise orthonormality is used. -/
theorem combination_square (s : Finset ι) (c : ι → ℝ) :
    (∫ x, A.combination s c x * A.combination s c x ∂round) =
      ∑ i ∈ s, (c i)^2 := by
  rw [A.integral_combination s c (A.combination s c)
    (fun j => integrable ((A.cont j).mul (A.continuous_combination s c)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [swap (A.Y i) (A.combination s c), A.combination_mode, ite_eq_left hi, sq]

/-- Bessel's inequality for every finite collection of modes and measurable
real input bounded in absolute value by 1. -/
theorem bessel {b : Center → ℝ} (mb : Measurable b) (hb : ∀ x, |b x| ≤ 1) (s : Finset ι) :
    (∑ i ∈ s, (∫ x, b x * A.Y i x ∂round)^2) ≤ 1 := by
  let c := fun i => ∫ x, b x * A.Y i x ∂round
  let g := A.combination s c
  have hg : Continuous g := A.continuous_combination s c
  have bound : ∀ᵐ x ∂round, ‖b x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x
  have times (f : Center → ℝ) (hf : Continuous f) :
      Integrable (fun x => f x * b x) round := by
    have h := (integrable (μ := round) hf).bdd_mul mb.aestronglyMeasurable bound
    simpa only [mul_comm (b _)] using h
  have gb : (∫ x, g x * b x ∂round) = ∑ i ∈ s, (c i)^2 := by
    unfold g
    rw [A.integral_combination s c b (fun j => times (A.Y j) (A.cont j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [swap (A.Y i) b, sq]
  have gg : (∫ x, g x * g x ∂round) = ∑ i ∈ s, (c i)^2 := A.combination_square _ _
  have h₁ : Integrable (fun x => 2 * (g x * b x)) round := (times g hg).const_mul 2
  have h₂ : Integrable (fun x => g x * g x) round := integrable (hg.mul hg)
  have main := integral_mono (h₁.sub h₂) (integrable_const (1 : ℝ)) (by
    intro x
    change 2 * (g x * b x) - g x * g x ≤ 1
    nlinarith [sq_nonneg (g x - b x), (sq_le_one_iff_abs_le_one (b x)).mpr (hb x)])
  change (∫ x, 2 * (g x * b x) - g x * g x ∂round) ≤ (∫ _x : Center, (1 : ℝ) ∂round) at main
  rw [integral_sub h₁ h₂, integral_const_mul, gb, gg] at main
  have measure : (∫ _x : Center, (1 : ℝ) ∂round) = 1 := by simp
  change (∑ i ∈ s, (c i)^2) ≤ 1
  linarith only [measure, main]

end Modes
end Thomson.Spherical
