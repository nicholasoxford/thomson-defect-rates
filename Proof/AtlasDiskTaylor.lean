module

public import AtlasWindow
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # Comparison on one lift of a scaled spherical disk -/
noncomputable section
namespace Thomson.Competitor
open Real Planar Filter Topology Set Metric MeasureTheory

structure DiskTaylor (F : Vec → Point) (d H L : ℝ) : Prop where
  nonneg : 0 ≤ H
  size : 2 ≤ L
  cost : 100*H ≤ L
  deep : 2000000*L ≤ d
  diff : ∀ u : Vec, ‖u‖ ≤ d/65536 → DifferentiableAt ℝ F u
  hess : ∀ u : Vec, ‖u‖ ≤ d/65536 →
    DifferentiableAt ℝ (fderiv ℝ F) u ∧ ‖fderiv ℝ (fderiv ℝ F) u‖ ≤ H/d^2

namespace DiskTaylor

variable {F : Vec → Point} {d H L : ℝ} {v : Index} {x y : Vec}

theorem qnorm (x : Vec) :
    ‖x‖^2 ≤ quad Strain.zero x ∧ quad Strain.zero x ≤ 2*‖x‖^2 := by
  rw [quad_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |x.1| |x.2| with k|k
  · rw [max_eq_right k,sq_abs]
    have e := pow_le_pow_left₀ (abs_nonneg _) k 2
    rw [sq_abs,sq_abs] at e
    constructor <;> linarith only [e,sq_nonneg x.1]
  · rw [max_eq_left k,sq_abs]
    have e := pow_le_pow_left₀ (abs_nonneg _) k 2
    rw [sq_abs,sq_abs] at e
    constructor <;> linarith only [e,sq_nonneg x.2]

theorem node_norm (v : Index) : ‖node v‖ ≤ nodeRadius v :=
  le_sqrt_of_sq_le (qnorm _).1

theorem pos (t : DiskTaylor F d H L) : 0 < d := by linarith only [t.size,t.deep]


theorem slope (t : DiskTaylor F d H L) (hx : ‖x‖ ≤ d/65536) :
    ‖fderiv ℝ F x - fderiv ℝ F 0‖ ≤ H/d^2 * ‖x‖ := by
  have le (u : Vec) (hu : u ∈ closedBall (0 : Vec) (d/65536)) := t.hess u
    (by simpa only [mem_closedBall,dist_zero_right] using hu)
  have b := (convex_closedBall (0 : Vec) (d/65536)).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (le u hu).1) (fun u hu => (le u hu).2)
    (mem_closedBall_self (div_nonneg t.pos.le (by norm_num)))
    (mem_closedBall.mpr ((dist_zero_right x).le.trans hx))
  rwa [sub_zero] at b

theorem diff_error (t : DiskTaylor F d H L) {R : ℝ} (hr : R ≤ d/65536)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖F x - F y - fderiv ℝ F 0 (x-y)‖ ≤ H/d^2*R*‖x-y‖ := by
  have le (u : Vec) (hu : u ∈ closedBall (0 : Vec) R) : ‖u‖ ≤ R := by
    simpa only [mem_closedBall,dist_zero_right] using hu
  have bound (u : Vec) (hu : u ∈ closedBall (0 : Vec) R) :
      ‖fderiv ℝ F u - fderiv ℝ F 0‖ ≤ H/d^2 * R :=
    (t.slope ((le u hu).trans hr)).trans (mul_le_mul_of_nonneg_left (le u hu)
      (div_nonneg t.nonneg (sq_nonneg _)))
  exact (convex_closedBall (0 : Vec) R).norm_image_sub_le_of_norm_fderiv_le'
    (fun u hu => t.diff u ((le u hu).trans hr)) bound
    (mem_closedBall.mpr ((dist_zero_right y).le.trans hy))
    (mem_closedBall.mpr ((dist_zero_right x).le.trans hx))

end DiskTaylor
end Thomson.Competitor

