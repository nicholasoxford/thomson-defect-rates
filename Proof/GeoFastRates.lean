module

public import GeoAssemble

@[expose] public section

/-! # Counts without any energy comparison for sufficiently fast tolerances -/
noncomputable section
namespace Thomson.Email
open Filter Topology Real Trade DyadicGeo.ShellMix

private theorem loss_order :
    Tendsto (fun n => (loss n)^4 / h n) atTop (𝓝 0) := by
  let C := 8*(√(8*π/√3))^2
  have e : Tendsto (fun n => C^4 * (h n)^7) atTop (𝓝 0) := by
    simpa using (h_zero.pow 7).const_mul (C^4)
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos := h_pos hn
  unfold loss spacing C
  field_simp

theorem fast_tolerance (η : ℕ → ℝ) (shr : Shrinks η)
    (fast : Tendsto (fun n => (η n)^4 / h n) atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Ground n,
      M < h n * (min (K n x (η n)) (geodesicCount n x (η n)) : ℝ) ∧
      M < h n * ((exceptionsFor n x (η n)).card : ℝ) := by
  let t (n : ℕ) := η n + loss n
  have lim : Tendsto t atTop (𝓝 0) := by simpa [t] using shr.2.add loss_zero
  have cost : Tendsto (fun n => (t n)^4 / h n) atTop (𝓝 0) := by
    have up : Tendsto (fun n => 16*((η n)^4/h n+(loss n)^4/h n)) atTop (𝓝 0) := by
      simpa using (fast.add loss_order).const_mul 16
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_nonneg (by positivity) (h_pos hn).le
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← add_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (h_pos hn).le
    have ht := shr.1 n
    have nn : 0 ≤ loss n := by unfold loss; positivity
    rcases le_total (η n) (loss n) with a|a
    · have l : t n ≤ 2*loss n := by unfold t; linarith only [a]
      have r := pow_le_pow_left₀ (by unfold t; positivity) l 4
      linarith only [r,show 0 ≤ (η n)^4 by positivity]
    · have l : t n ≤ 2*η n := by unfold t; linarith only [a]
      have r := pow_le_pow_left₀ (by unfold t; positivity) l 4
      linarith only [r,show 0 ≤ (loss n)^4 by positivity]

  filter_upwards [geometry.shell.uniform cost M,eventually_gt_atTop 0,
    lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100000))] with n hi hn small
  intro x
  have le : η n ≤ t n := le_add_of_nonneg_right (by unfold loss; positivity)
  have hp := (shr.1 n).le.trans le
  have b := hi x
  change M < h n * (StrainCounts.D (cappedErrors n x) (t n) : ℝ) at b
  rw [radial_eq_tail x hp small] at b
  have a := lower_both x (shr.1 n) (le.trans (small.le.trans (by norm_num)))
    (le_refl (t n))
  exact ⟨b.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast a) (h_pos hn).le),
    b.trans_le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (radial_le_simultaneous x hp le)) (h_pos hn).le)⟩

end Thomson.Email

