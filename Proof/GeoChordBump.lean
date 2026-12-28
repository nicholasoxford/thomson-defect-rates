module

public import GeoRoundKernel
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# A compact polynomial kernel in ambient space

The support radius is r. The manuscript parameter is 2r.
The factor 28 is for probability measure on the unit sphere.
-/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open Set Filter Topology Metric

def positive (m : ℕ) (x : ℝ) := max x 0 ^ m

theorem positive_derivative {m : ℕ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (positive (m+1)) (((m:ℝ)+1)*positive m x) x := by
  have power (z : ℝ) : HasDerivAt (fun y : ℝ => y^(m+1)) (((m:ℝ)+1)*z^m) z := by
    simpa using! (hasDerivAt_id' z).pow (m+1)
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp only [positive,max_eq_right h.le,zero_pow hm.ne',mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iic_mem_nhds h] with y hy
    simp [positive,max_eq_right (mem_Iic.mp hy)]
  · simp only [positive,max_self,zero_pow hm.ne',mul_zero]
    have l : HasDerivWithinAt (positive (m+1)) 0 (Iic 0) 0 := by
      refine (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr ?_ (by simp [positive])
      intro y hy
      simp [positive,max_eq_right (mem_Iic.mp hy)]
    have u : HasDerivWithinAt (positive (m+1)) 0 (Ici 0) 0 := by
      have q := power 0
      rw [zero_pow hm.ne',mul_zero] at q
      refine q.hasDerivWithinAt.congr ?_ (by simp [positive])
      intro y hy
      rw [positive,max_eq_left (mem_Ici.mp hy)]
    exact (l.union u).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · simp only [positive,max_eq_left h.le]
    apply (power x).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds h] with y hy
    rw [positive,max_eq_left (mem_Ici.mp hy)]


theorem positive_smooth (n : ℕ) {m : ℕ} (hm : n < m) : ContDiff ℝ n (positive m) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    unfold positive
    fun_prop
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have d := positive_derivative (show 0 < m by omega)
      rw [Nat.cast_succ,contDiff_succ_iff_deriv]
      refine ⟨fun z => (d z).differentiableAt,by simp,?_⟩
      rw [show deriv (positive (m+1)) = fun x => ((m:ℝ)+1)*positive m x from
        funext fun x => (d x).deriv]
      exact contDiff_const.mul (ih (by omega : n < m))

def bump (r : ℝ) (x : Point) : ℝ := 28/r^2 * positive 6 (1-‖x‖^2/r^2)

theorem bump_smooth (r : ℝ) : ContDiff ℝ 2 (bump r) := by
  have H : ContDiff ℝ 2 (positive 6) := by
    simpa using positive_smooth 2 (by decide : 2 < 6)
  exact contDiff_const.mul (H.comp (contDiff_const.sub
    ((contDiff_id.norm_sq ℝ).div_const (r^2))))

theorem bump_zero {r : ℝ} (hr : 0 < r) {x : Point} (hx : r ≤ ‖x‖) : bump r x = 0 := by
  have t := (one_le_div (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hr.le hx 2)
  simp [bump,positive,max_eq_right (sub_nonpos.mpr t)]

theorem bump_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (bump r) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 r) ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  exact bump_zero hr (le_of_not_ge hx)

end Thomson.DyadicGeo.SourceKernel

