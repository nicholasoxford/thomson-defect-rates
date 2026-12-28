module

public import AtlasBlend
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # Local form of a finite chain of regularized translations

There are N+1 polynomials and N internal tips. At each point of the
strip the combination agrees on a whole neighborhood with a single
polynomial or with one blend of two consecutive polynomials.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Filter Topology Finset

variable {N j : ℕ}
def telescope (N : ℕ) (H S : ℕ → ℝ) :=
  H 0 + ∑ i ∈ range N, S i * (H (i+1)-H i)

theorem telescope_step (N : ℕ) (H S : ℕ → ℝ) :
    telescope (N+1) H S = telescope N H S + S N*(H (N+1)-H N) := by
  simp only [telescope,sum_range_succ,add_assoc]

theorem one_side (H S : ℕ → ℝ) (one : ∀ i < N, S i = 1) :
    telescope N H S = H N := by
  induction N with
  | zero => simp [telescope]
  | succ n ih =>
    rw [telescope_step,ih (fun i h => one i (Nat.lt_succ_of_lt h)),one n (Nat.lt_succ_self n)]
    ring

theorem stop (H S : ℕ → ℝ) (hj : j ≤ N)
    (zero : ∀ i, j ≤ i → i < N → S i = 0) :
    telescope N H S = telescope j H S := by
  induction N, hj using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [telescope_step,ih (fun i le lt => zero i le (Nat.lt_succ_of_lt lt)),
        zero n h (Nat.lt_succ_self _),zero_mul,add_zero]

theorem single (H S : ℕ → ℝ) (hj : j ≤ N)
    (one : ∀ i < j, S i = 1)
    (zero : ∀ i, j ≤ i → i < N → S i = 0) :
    telescope N H S = H j :=
  (stop H S hj zero).trans (one_side H S one)

theorem between (H S : ℕ → ℝ) (hj : j < N)
    (one : ∀ i < j, S i = 1)
    (zero : ∀ i, j < i → i < N → S i = 0) :
    telescope N H S = H j + S j*(H (j+1)-H j) := by
  rw [stop H S hj zero,telescope_step,one_side H S one]

def weight (a γ : ℝ) (z : ℝ × ℝ) := step (z.1-a,z.2,γ)

def patched (N : ℕ) (a : ℕ → ℝ) (γ : ℝ) (H : ℕ → ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  telescope N (fun i => H i z) (fun i => weight (a i) γ z)

variable {w γ a : ℝ} {z : ℝ × ℝ}

theorem far (hw : 0 < w) (hg : 0 < γ) (small : γ ≤ w/4)
    (hz : |z.2| ≤ w/4) (ha : w/4 ≤ |z.1-a|) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 z, weight a γ q = if z.1 ≤ a then 0 else 1 := by
  have t : z.2^2+γ^2 < 3*(z.1-a)^2 := by
    have a1 := pow_le_pow_left₀ (abs_nonneg _) hz 2
    have a2 := pow_le_pow_left₀ hg.le small 2
    have a3 := pow_le_pow_left₀ (show 0 ≤ w/4 by positivity) ha 2
    rw [sq_abs] at a1 a3
    linarith only [a1,a2,a3,sq_pos_of_pos hw]
  have near : ∀ᶠ q : ℝ × ℝ in 𝓝 z, q.2^2+γ^2 < 3*(q.1-a)^2 :=
    (isOpen_lt (by fun_prop : Continuous (fun q : ℝ × ℝ => q.2^2+γ^2))
      (by fun_prop : Continuous (fun q : ℝ × ℝ => 3*(q.1-a)^2))).mem_nhds t
  have ne (q : ℝ × ℝ) : (q.1-a,q.2,γ) ≠ (0:Space) :=
    fun eq => hg.ne' (congrArg (fun x : Space => x.2.2) eq)
  split
  · next le =>
    have lt : z.1 < a := lt_of_le_of_ne le (fun h => by
      rw [h,sub_self,abs_zero] at ha
      linarith only [hw,ha])
    filter_upwards [near, continuous_fst.continuousAt.eventually (gt_mem_nhds lt)] with q h hq
    exact (fixed (ne q) h.le).1 (sub_nonpos.mpr (le_of_lt hq))
  · next gt =>
    filter_upwards [near, continuous_fst.continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge gt))] with q h hq
    exact (fixed (ne q) h.le).2 (sub_nonneg.mpr (le_of_lt hq))

