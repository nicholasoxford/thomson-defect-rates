module

public import HoleMeanMoments

@[expose] public section

/-!
# Mean and absolute integral of the empty-cap polynomial

The exact ratio is bounded directly for every positive population. No
asymptotic threshold is necessary.
-/
noncomputable section
namespace Thomson.Hole
open MeasureTheory Real Set Legendre RoundCenter Spherical
attribute [local instance] holeMeas holeBor

def loss (n k : ℕ) := 6*(n:ℝ) / (3.05^2 * ((k:ℝ)^2 + 3*k + 3))

theorem loss_cutoff (n : ℕ) : loss n (cutoff n) ≤ 9/10 := by
  have lt : 0.85 * √(n:ℝ) < (cutoff n:ℝ) + 1 := by
    simpa [cutoff,h] using Nat.lt_floor_add_one (0.85 / h n)
  have sq := pow_le_pow_left₀ (by positivity) lt.le 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at sq
  unfold loss
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (cutoff n)]

private def peak (k : ℕ) (t : ℝ) := (F k t)^2 / Z k
private def penalty (n k : ℕ) (t : ℝ) :=
  (2*(n:ℝ)/3.05^2) * ((1-t)*(F k t)^2) / Z k

private theorem split_Q (n k : ℕ) (t : ℝ) : Q n k t = peak k t - penalty n k t := by
  unfold Q peak penalty
  ring

private theorem peak_int (z : Center) (k : ℕ) :
    Integrable (fun x => peak k (height z x)) round :=
  integrable ((((continuous_F k).comp (height_cont z)).pow 2).div_const _)

private theorem penalty_int (z : Center) (n k : ℕ) :
    Integrable (fun x => penalty n k (height z x)) round :=
  integrable ((continuous_const.mul ((continuous_const.sub (height_cont z)).mul
    (((continuous_F k).comp (height_cont z)).pow 2))).div_const _)

variable {ι : Type} [DecidableEq ι] (A : Modes ι)
include A

private theorem peak_mean (z : Center) (k : ℕ) :
    (∫ x, peak k (height z x) ∂round) = 1 := by
  unfold peak
  rw [integral_div, F_sq A, div_self (Z_pos k).ne']

private theorem penalty_mean (z : Center) (n k : ℕ) :
    (∫ x, penalty n k (height z x) ∂round) = loss n k := by
  unfold penalty
  rw [integral_div, integral_const_mul, F_weighted A, loss, Z]
  field_simp

theorem mean (z : Center) (n k : ℕ) :
    (∫ x, Q n k (height z x) ∂round) = 1 - loss n k := by
  simp only [split_Q]
  rw [integral_sub (peak_int z k) (penalty_int z n k), peak_mean A, penalty_mean A]

theorem abs_mean (z : Center) (n k : ℕ) :
    (∫ x, |Q n k (height z x)| ∂round) ≤ 1 + loss n k := by
  have maj (x : Center) : |Q n k (height z x)| ≤
      peak k (height z x) + penalty n k (height z x) := by
    have nonneg : 0 ≤ 1-height z x := sub_nonneg.mpr (height_bounds z x).2
    have hz := Z_pos k
    have a : 0 ≤ peak k (height z x) := by unfold peak; positivity
    have b : 0 ≤ penalty n k (height z x) := by unfold penalty; positivity
    rw [split_Q, abs_le]
    constructor <;> linarith only [a,b]
  have qc : Continuous (fun x => |Q n k (height z x)|) :=
    ((continuous_Q n k).comp (height_cont z)).abs
  calc
    _ ≤ (∫ x, peak k (height z x) + penalty n k (height z x) ∂round) :=
      integral_mono (integrable qc) ((peak_int z k).add (penalty_int z n k)) maj
    _ = _ := by rw [integral_add (peak_int z k) (penalty_int z n k), peak_mean A,
      penalty_mean A]

theorem mean_lower {n : ℕ} (z : Center) (_hn : 0 < n) :
    1/100 ≤ ∫ x, Q n (cutoff n) (height z x) ∂round := by
  rw [mean A]
  linarith only [loss_cutoff n]

theorem l1 {n : ℕ} (z : Center) (_hn : 0 < n) :
    (∫ x, |Q n (cutoff n) (height z x)| ∂round) ≤ 3 := by
  exact (abs_mean A z n (cutoff n)).trans (by linarith only [loss_cutoff n])

end Thomson.Hole
