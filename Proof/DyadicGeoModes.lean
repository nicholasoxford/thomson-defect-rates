module

public import DyadicGeoAverage

@[expose] public section

/-!
# Interpolation for the linear connection term
We test a finite expansion against the actual cap average. Writing the
expansion with coefficients λ v, λ = 1 + j(j+1), the two input bounds are
the squared negative-order 2 and 1 norms of the expansion, respectively.
Cauchy–Schwarz gives the negative-order 3/2 estimate directly.
-/

noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
attribute [local instance] Spherical.sphMeas Spherical.sphBor
variable {ι : Type} [DecidableEq ι] (A : Modes ι)

def freq (i : ι) : ℝ := 1 + (A.degree i:ℝ) * ((A.degree i:ℝ)+1)

theorem freq_pos (i : ι) : 0 < freq A i := by unfold freq; positivity

def linear (s : Finset ι) (v : ι → ℝ) (f : Center → ℝ) :=
  ∑ i ∈ s, freq A i * v i * (∫ z, f z * A.Y i z ∂round)

def modesBound (s : Finset ι) (v : ι → ℝ) (B U r : ℝ) :=
  (∑ i ∈ s, (v i)^2) ≤ B*U^2 ∧
    (∑ i ∈ s, freq A i * v i^2) ≤ B*U^2/r^2

variable {B U r α : ℝ} {s : Finset ι} {v : ι → ℝ}

theorem dual_estimate (hp : 0 < r) (bd : modesBound A s v B U r) :
    (∑ i ∈ s, √(freq A i) * v i^2) ≤ B*U^2/r := by
  have pair (i : ι) (_ : i ∈ s) :
      2*r * (√(freq A i) * v i^2) ≤ v i^2 + r^2 * (freq A i * v i^2) := by
    have e := sq_nonneg (v i - r * √(freq A i) * v i)
    have m := congrArg (fun q : ℝ => r^2*q*v i^2) (Real.sq_sqrt (freq_pos A i).le)
    linarith only [e,m]
  have main := Finset.sum_le_sum pair
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at main
  have b := (le_div_iff₀ (sq_pos_of_pos hp)).mp bd.2
  rw [le_div_iff₀ hp]
  linarith only [main,b,bd.1]

theorem cap_estimate (bp : 1 ≤ B) (up : 0 ≤ U) (rp : 0 < r)
    (ha : 0 < α) (hs : α ≤ 1/10) {b : Center → ℝ}
    (hb : Measurable b) (bounded : ∀ z, |b z| ≤ 1) (bd : modesBound A s v B U r) :
    linear A s v (CapLip.average α b) ≤ 3*B*(U/√r) := by
  let c (i : ι) := ∫ z, CapLip.average α b z * A.Y i z ∂round
  let p (i : ι) := √(√(freq A i)) * v i
  let q (i : ι) := √(√(freq A i)) * √(freq A i) * c i
  have p2 (i : ι) : p i^2 = √(freq A i) * v i^2 := by
    rw [show p i = _ from rfl,mul_pow,sq_sqrt (sqrt_nonneg _)]
  have q2 (i : ι) : q i^2 = Legendre.weight (A.degree i) * c i^2 := by
    unfold q
    rw [mul_pow,mul_pow,sq_sqrt (sqrt_nonneg _),sq_sqrt (freq_pos A i).le,
      mul_comm (√(freq A i))]
    rfl
  have pq (i : ι) : p i*q i = freq A i * v i * c i := by
    unfold p q
    calc
      _ = (√(√(freq A i)))^2 * √(freq A i) * v i * c i := by ring
      _ = _ := by rw [sq_sqrt (sqrt_nonneg _),mul_self_sqrt (freq_pos A i).le]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s p q
  simp_rw [pq,p2,q2] at cs
  have nn : 0 ≤ ∑ i ∈ s, Legendre.weight (A.degree i)*c i^2 :=
    Finset.sum_nonneg fun _ _ => by unfold Legendre.weight; positivity
  have bp' : 0 < B := by linarith only [bp]
  have tmp := mul_le_mul (dual_estimate A rp bd) (A.sobolev ha hs hb bounded s)
    nn (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  apply (cs.trans tmp).trans
  rw [mul_pow, div_pow, sq_sqrt rp.le]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (show 48*α ≤ 9*B by linarith only [bp,hs])
    (sq_nonneg U)]

end Thomson.DyadicGeo
