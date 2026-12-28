module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A pointwise bound for the three rotation axes

The vector estimate is needed only where the matrix does not vanish.
Rescaling the vector by the radius puts each of its coordinates under
the same square bound as each matrix coefficient.
-/
noncomputable section
namespace Thomson.DyadicGeo

def interaction (M : Fin 3 × Fin 3 → ℝ) (v : Fin 3 → ℝ) (a : Fin 3) :=
  (∑ b, M (a,b) * v b) - (∑ b, M (b,b)) * v a

theorem interaction_bound {r B D : ℝ} {M : Fin 3 × Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hm : (∑ a, (M a)^2) ≤ B*D)
    (hv : M ≠ 0 → (∑ a, (v a)^2) ≤ B*D / r^2) :
    (∑ a, |interaction M v a|) ≤ 18*(B*D/r) := by
  by_cases h : M = 0
  · subst M
    simp only [interaction, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hB hD) hr.le)
  have coeff (i : Fin 3 × Fin 3) : (M i)^2 ≤ B*D :=
    (Finset.single_le_sum (f := fun a => (M a)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hm
  have vector (a : Fin 3) : (v a)^2 * r^2 ≤ B*D :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mp ((Finset.single_le_sum (f := fun b => (v b)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans (hv h))
  have product (i : Fin 3 × Fin 3) (a : Fin 3) : |M i * v a| ≤ B*D/r := by
    rw [le_div_iff₀ hr, ← abs_of_pos hr, ← abs_mul]
    apply abs_le.mpr
    constructor
    · linarith only [coeff i,vector a,sq_nonneg (M i + v a*r)]
    · linarith only [coeff i,vector a,sq_nonneg (M i - v a*r)]
  have axis (a : Fin 3) : |interaction M v a| ≤ 6*(B*D/r) := by
    rw [interaction, Finset.sum_mul]
    refine (abs_sub _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
    have p := Finset.sum_le_sum (s := Finset.univ) (fun b _ => product (a,b) b)
    have q := Finset.sum_le_sum (s := Finset.univ) (fun b _ => product (b,b) a)
    refine (add_le_add p q).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun a _ => axis a)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem interaction_sum_bound (s : Finset ℕ) {B : ℝ} {r D : ℕ → ℝ}
    {A : ℕ → Fin 3 × Fin 3 → ℝ} {w : ℕ → Fin 3 → ℝ}
    (hr : ∀ i ∈ s, 0 < r i) (hB : 0 ≤ B) (hD : ∀ i ∈ s, 0 ≤ D i)
    (hm : ∀ i ∈ s, (∑ a, (A i a)^2) ≤ B*D i)
    (hv : ∀ i ∈ s, A i ≠ 0 → (∑ a, (w i a)^2) ≤ B*D i / (r i)^2) :
    (∑ a, |∑ i ∈ s, interaction (A i) (w i) a|) ≤ (18*B)*∑ i ∈ s, D i / r i := by
  calc
    _ ≤ ∑ a, ∑ i ∈ s, |interaction (A i) (w i) a| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, ∑ a, |interaction (A i) (w i) a| := Finset.sum_comm
    _ ≤ ∑ i ∈ s, 18*(B*D i/r i) :=
      Finset.sum_le_sum fun i hi => interaction_bound (hr i hi) hB (hD i hi) (hm i hi) (hv i hi)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

end Thomson.DyadicGeo
