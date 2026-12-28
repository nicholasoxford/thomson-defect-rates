module

public import AtlasScaleNorm
public import AtlasCutoff

@[expose] public section

/-!
# Multiplying the edge primitive by the two-sided cutoff

The value scale is the width of the whole strip. The derivative scale
may be much smaller at a tip. The term in Leibniz's rule with every
derivative on the cutoff pays for the larger value scale separately.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Finset
open scoped ContDiff

structure TwoScale (K : Grid → ℝ) (p : Grid) (A h w r : ℝ) : Prop where
  smooth : ContDiff ℝ 3 K
  value : |K p| ≤ A*h*w
  bound : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i K p‖ ≤ A*h*r / r^i

variable {K G : Grid → ℝ} {p : Grid} {A B h w r : ℝ}

private theorem smaller_scale {Z : ℝ} (hr : 0 < r) (le : r ≤ w) (nn : 0 ≤ Z)
    (k : ℕ) (hk : 1 ≤ k) : Z*w/w^k ≤ Z*r/r^k := by
  cases k with
  | zero => exact False.elim (by omega)
  | succ k =>
    rw [pow_succ,pow_succ,mul_div_mul_right _ _ (hr.trans_le le).ne',
      mul_div_mul_right _ _ hr.ne']
    exact div_le_div_of_nonneg_left nn (by positivity) (pow_le_pow_left₀ hr.le le _)

theorem Control.toTwoScale (k : Control K p (A*h*w) w) (hr : 0 < r) (le : r ≤ w)
    (ha : 0 ≤ A) (hh : 0 ≤ h) : TwoScale K p A h w r := by
  refine ⟨k.smooth,?_,fun i lo hi => (k.bound _ hi).trans ?_⟩
  · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,div_one] using
      k.bound 0 (by decide)
  · exact smaller_scale hr le (by positivity) i lo

theorem TwoScale.mul_left (k : TwoScale K p A h w r) (g : Control G p B w)
    (hr : 0 < r) (le : r ≤ w) (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 ≤ h) :
    TwoScale (G*K) p (8*A*B) h w r := by
  have hw := hr.trans_le le
  have small := g.weaken hr le hb
  rw [mul_comm G K]
  refine ⟨k.smooth.mul g.smooth,?_,?_⟩
  · have b : |G p| ≤ B := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,div_one] using
        g.bound 0 (by decide)
    rw [Pi.mul_apply,abs_mul]
    refine (mul_le_mul k.value b (abs_nonneg _) (by positivity)).trans ?_
    linarith only [show 0 ≤ A*h*w*B by positivity]
  intro n lo hi
  refine (norm_iteratedFDeriv_mul_le k.smooth g.smooth p (by exact_mod_cast hi : (n:ℕ∞ω) ≤ 3)).trans ?_
  have count : (∑ i ∈ range (n+1), (n.choose i:ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  have power : (2:ℝ)^n ≤ 8 := (pow_le_pow_right₀ (by norm_num) hi).trans_eq (by norm_num)
  refine le_trans (b := (2:ℝ)^n * (A*h*B*r/r^n)) ?_
    ((mul_le_mul_of_nonneg_right power (by positivity : 0 ≤ A*h*B*r/r^n)).trans_eq (by ring))
  rw [←count,sum_mul]
  apply sum_le_sum
  intro i hi'
  have il := Nat.le_of_lt_succ (mem_range.mp hi')
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,Nat.sub_zero]
    refine (mul_le_mul k.value (g.bound n hi) (norm_nonneg _) (by positivity)).trans ?_
    exact (show A*h*w*(B/w^n) = A*h*B*w/w^n by ring).le.trans
      (smaller_scale hr le (by positivity) _ lo)
  · have first := k.bound (i+1) (Nat.succ_pos _) (il.trans hi)
    have second := small.bound _ ((Nat.sub_le n (i+1)).trans hi)
    refine (mul_le_mul first second (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_div_comm,←pow_add,Nat.add_sub_of_le il]
    ring

theorem cutoff_control (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w L s : ℝ} {X Y : Grid → ℝ} {p : Grid},
      0 < w → w ≤ 1 → w ≤ L → ContDiff ℝ 3 X → ContDiff ℝ 3 Y →
      coord_bound D X p → coord_bound D Y p → Control (cutoff w L s X Y) p C w := by
  obtain ⟨C,pos,bound⟩ := cutoff_bound D
  exact ⟨C,pos,fun hw ws le hX hY x y =>
    ⟨cutoff_smooth hX hY _ _ _,bound hw ws le hX hY x y⟩⟩

end Thomson.Competitor.Cylinder.Blend

