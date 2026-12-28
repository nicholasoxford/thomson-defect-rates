module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation in a centered second difference

Apply the mean value theorem separately on each half of the interval.
The resulting difference of slopes samples the second derivative over
a segment of length at most two. For a change in a parameter, a final
application in that parameter controls the second derivative difference.
-/
namespace Thomson.Competitor
open Set

private theorem slope_sample {f g : ℝ → ℝ} {a b : ℝ} (lt : a < b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo a b, g t = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f g lt (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => df x (Ioo_subset_Icc_self hx))

theorem centered_difference {f g h : ℝ → ℝ} {C : ℝ}
    (df : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt g (h t) t)
    (bound : ∀ t ∈ Icc (-1:ℝ) 1, |h t| ≤ C) :
    |f 1 + f (-1) - 2*f 0| ≤ 2*C := by
  obtain ⟨x,hx,left⟩ := slope_sample (f := f) (g := g) (by norm_num : (-1:ℝ) < 0)
    (fun t ht => df t ⟨ht.1,ht.2.trans zero_le_one⟩)
  obtain ⟨y,hy,right⟩ := slope_sample (f := f) (g := g) zero_lt_one
    (fun t ht => df t ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩)
  have xy := hx.2.trans hy.1
  obtain ⟨z,hz,mid⟩ := slope_sample (f := g) (g := h) xy
    (fun t ht => dg t ⟨hx.1.le.trans ht.1,ht.2.trans hy.2.le⟩)
  have estimate := bound z ⟨(hx.1.trans hz.1).le,(hz.2.trans hy.2).le⟩
  have dist : |y-x| ≤ 2 := by
    rw [abs_of_pos (sub_pos.mpr xy)]
    linarith only [hx.1,hy.2]
  norm_num at left right
  rw [show f 1 + f (-1) - 2*f 0 = g y - g x by linarith only [left,right],
    ← (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp mid, abs_mul, mul_comm]
  exact mul_le_mul dist estimate (abs_nonneg _) (by norm_num)

theorem mixed_difference {F G H T : ℝ → ℝ → ℝ} {C : ℝ}
    (dF : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s => F s y) (G x y) x)
    (dG : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s => G s y) (H x y) x)
    (dH : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivAt (H x) (T x y) y)
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |T x y| ≤ C) :
    |(F 1 1 + F (-1) 1 - 2*F 0 1) - (F 1 0 + F (-1) 0 - 2*F 0 0)| ≤ 2*C := by
  have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have r : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h : ∀ x ∈ Icc (-1:ℝ) 1, |H x 1 - H x 0| ≤ C := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := slope_sample zero_lt_one (dH x hx)
    rw [sub_zero,div_one] at eq
    rw [← eq]
    exact bound x hx y (Ioo_subset_Icc_self hy)
  rw [show (F 1 1 + F (-1) 1 - 2*F 0 1) - (F 1 0 + F (-1) 0 - 2*F 0 0) =
    (F 1 1 - F 1 0) + (F (-1) 1 - F (-1) 0) - 2*(F 0 1 - F 0 0) by ring]
  exact centered_difference (f := fun x => F x 1 - F x 0)
    (g := fun x => G x 1 - G x 0) (h := fun x => H x 1 - H x 0)
    (fun x hx => (dF x hx 1 r).sub (dF x hx 0 l))
    (fun x hx => (dG x hx 1 r).sub (dG x hx 0 l)) h

end Thomson.Competitor

