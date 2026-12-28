module

public import HoleMeanCore

@[expose] public section

/-!
# Exact finite degree moments for the cap detector

The three-term recurrence telescopes to (1-t)F = P₀ + ... + Pₖ - (k+1)Pₖ₊₁.
This avoids all asymptotic estimates of adjacent coefficients.
-/
noncomputable section
namespace Thomson.Hole
open MeasureTheory Real Set Legendre RoundCenter Spherical
attribute [local instance] holeMeas holeBor

private def flux (k j : ℕ) (t : ℝ) : ℝ :=
  j * ((p k j + 1) * L j t - p k j * L (j-1) t)

private theorem one_step (k j : ℕ) (t : ℝ) :
    (1-t) * ((2*(j:ℝ)+1)*p k j*L j t) = L j t + flux k j t - flux k (j+1) t := by
  cases j with
  | zero => simp [flux, p, L]; ring
  | succ j =>
    have rel : (2*(j:ℝ)+3) * t * L (j+1) t =
        ((j:ℝ)+2)*L (j+2) t + ((j:ℝ)+1)*L j t := by
      rw [mul_assoc, mul_L]
      field_simp
    unfold flux p
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    linear_combination -((k:ℝ)-j)*rel

theorem window (k : ℕ) (t : ℝ) :
    (1-t)*F k t = (∑ j ∈ Finset.range (k+1), L j t) - ((k:ℝ)+1) * L (k+1) t := by
  have aux (m : ℕ) :
      (1-t) * (∑ j ∈ Finset.range m, (2*(j:ℝ)+1)*p k j*L j t) =
        (∑ j ∈ Finset.range m, L j t) - flux k m t := by
    induction m with
    | zero => simp [flux]
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, one_step, Finset.sum_range_succ]; ring
  rw [F, aux]
  simp [flux,p]

private theorem p_sum (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), p k j) = ((k:ℝ)+1)*(k+2)/2 := by
  have aux (m : ℕ) : (∑ j ∈ Finset.range m, p k j) =
      m * (2*(k:ℝ)+3-m) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ,p]; ring
  rw [aux, Nat.cast_succ]
  ring

private theorem p_sq_sum (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), (2*(j:ℝ)+1)*(p k j)^2) = Z k := by
  have aux (m : ℕ) : (∑ j ∈ Finset.range m, (2*(j:ℝ)+1)*(p k j)^2) =
      m*(6*(k:ℝ)^2*m - 8*k*(m:ℝ)^2 + 18*k*m + 2*k + 3*(m:ℝ)^3 -
        12*(m:ℝ)^2 + 12*(m:ℝ) + 3) / 6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ,p]; ring
  rw [aux, Nat.cast_succ, Z]
  ring

private theorem cL (z : Center) (j : ℕ) : Continuous (fun x => L j (height z x)) :=
  (continuous_L j).comp (height_cont z)

private theorem cF (z : Center) (k : ℕ) : Continuous (fun x => F k (height z x)) :=
  (continuous_F k).comp (height_cont z)

theorem integrate_F (z : Center) (k : ℕ) (f : Center → ℝ) (hf : Continuous f) :
    (∫ x, F k (height z x) * f x ∂round) =
      ∑ i ∈ Finset.range (k+1), p k i * ((2*(i:ℝ)+1) *
        (∫ x, L i (height z x) * f x ∂round)) := by
  simp only [F, Finset.sum_mul, mul_assoc]
  have ok (i : ℕ) (_ : i ∈ Finset.range (k+1)) :
      Integrable (fun x => (2*(i:ℝ)+1) * (p k i * (L i (height z x) * f x))) round :=
    ((integrable ((cL z i).mul hf)).const_mul (p k i)).const_mul _
  rw [integral_finsetSum _ ok]
  simp only [integral_const_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {ι : Type} [DecidableEq ι] (A : Modes ι)
include A

theorem F_L (z : Center) (k j : ℕ) (hj : j ≤ k+1) :
    (∫ x, L j (height z x) * F k (height z x) ∂round) = p k j := by
  simp_rw [mul_comm (L j _) (F k _)]
  rw [integrate_F z k _ (cL z j)]
  simp only [A.kernel_kernel, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rcases hj.eq_or_lt with rfl | lt
  · simp [p]
  · rw [ite_eq_left lt]

theorem F_sq (z : Center) (k : ℕ) :
    (∫ x, (F k (height z x))^2 ∂round) = Z k := by
  simp_rw [sq (F k _)]
  rw [integrate_F z k _ (cF z k), ← p_sq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [F_L A z k i (Finset.mem_range.mp hi).le]
  ring

theorem F_weighted (z : Center) (k : ℕ) :
    (∫ x, (1-height z x) * (F k (height z x))^2 ∂round) = ((k:ℝ)+1)*(k+2)/2 := by
  have ok (i : ℕ) (_ : i ∈ Finset.range (k+1)) :
      Integrable (fun x => L i (height z x) * F k (height z x)) round :=
    integrable ((cL z i).mul (cF z k))
  have last : Integrable (fun x => ((k:ℝ)+1) * (L (k+1) (height z x) * F k (height z x))) round :=
    (integrable (μ := round) ((cL z (k+1)).mul (cF z k))).const_mul ((k:ℝ)+1)
  simp only [sq (F k _), ← mul_assoc, window]
  simp only [sub_mul, Finset.sum_mul,
    mul_assoc ((k:ℝ)+1)]
  rw [integral_sub (integrable_finsetSum _ ok) last, integral_finsetSum _ ok,
    integral_const_mul, F_L A z k (k+1) le_rfl]
  rw [show p k (k+1) = 0 by simp [p], mul_zero, sub_zero, ← p_sum]
  exact Finset.sum_congr rfl fun i hi => F_L A z k i (Finset.mem_range.mp hi).le

end Thomson.Hole
