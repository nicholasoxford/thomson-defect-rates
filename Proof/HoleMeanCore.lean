module

public import Addition
public import Shell

@[expose] public section

/-!
# The polynomial detecting empty caps

The coefficients are multiplied by k+1 relative to the draft. This
multiplies the square integral by (k+1)^2, leaving Q unchanged.
-/
noncomputable section
namespace Thomson.Hole
open MeasureTheory Real Set Legendre RoundCenter Spherical
local instance holeMeas : MeasurableSpace Center := borel Center
local instance holeBor : BorelSpace Center := ⟨rfl⟩

def p (k j : ℕ) : ℝ := (k:ℝ)+1-j

def F (k : ℕ) (t : ℝ) := ∑ j ∈ Finset.range (k+1), (2*(j:ℝ)+1)*p k j*L j t

def Z (k : ℕ) : ℝ := ((k:ℝ)+1)*(k+2)*((k:ℝ)^2+3*k+3)/6

def Q (n k : ℕ) (t : ℝ) := (1 - 2*(n:ℝ)*(1-t)/3.05^2) * (F k t)^2 / Z k

def cutoff (n : ℕ) := ⌊0.85 / h n⌋₊

theorem Z_pos (k : ℕ) : 0 < Z k := by unfold Z; positivity

theorem continuous_F (k : ℕ) : Continuous (F k) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_L j)

theorem continuous_Q (n k : ℕ) : Continuous (Q n k) := by
  unfold Q
  have := continuous_F k
  fun_prop

theorem sign {n : ℕ} (z y : Center) (hn : 0 < n)
    (far : 3.05 * h n ≤ dist z.val y.val) :
    Q n (cutoff n) (height z y) ≤ 0 := by
  have dd : dist z.val y.val ^ 2 = 2*(1-height z y) := by
    rw [dist_eq_norm, norm_sub_sq_real, z.property, y.property, height]
    ring
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3.05) (h_pos hn).le) far 2
  rw [dd, mul_pow, h, inv_pow, Real.sq_sqrt (by positivity), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at b
  unfold Q
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    (Z_pos _).le
  rw [sub_nonpos, le_div_iff₀ (by norm_num)]
  linarith only [b]

end Thomson.Hole
