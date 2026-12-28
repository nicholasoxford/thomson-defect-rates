module

public import AtlasCurveBound
public import AtlasPush
public import AtlasExterior

@[expose] public section

/-!
# Distant spherical cells

Uniform speed on the segments from the cell center controls their
separation. The second derivative of the first segment suffices for
the signed difference because the reference cell is centrally symmetric.
-/
noncomputable section
namespace Thomson.Competitor
open Planar MeasureTheory Set Real
attribute [local instance] sphereMeas sphereBorel

def scaledPoint (n : ℕ) (z : Center) : Point := radius n • z.val

theorem scaled_norm {n : ℕ} (hn : 0 < n) (z w : Center) :
    ‖scaledPoint n z - scaledPoint n w‖ = radius n * dist z w := by
  change _ = radius n * dist z.val w.val
  rw [scaledPoint,scaledPoint,← smul_sub,norm_smul,Real.norm_of_nonneg (radius_pos hn).le,
    dist_eq_norm]

theorem patch_norm {n : ℕ} (hn : 0 < n) (X Y : Vec → Center) (u v : Vec) :
    patchKernel n X Y u v = ‖scaledPoint n (X u) - scaledPoint n (Y v)‖⁻¹ := by
  rw [scaled_norm hn, mul_inv_rev,patchKernel,K,div_eq_mul_inv]
  rfl

def ray (n : ℕ) (X : Vec → Center) (u : Vec) (s : ℝ) :=
  scaledPoint n (X (s • u))

structure PathData (p : ℝ → Point) (L P : ℝ) where
  v : ℝ → Point
  a : ℝ → Point
  dp : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt p (v x) x
  dv : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt v (a x) x
  speed : ∀ x ∈ Icc (-1:ℝ) 1, ‖v x‖ ≤ L
  accel : ∀ x ∈ Icc (-1:ℝ) 1, ‖a x‖ ≤ L*P

variable {L P Q R : ℝ} {p q : ℝ → Point}

theorem PathData.travel (a : PathData p L P) (hL : 1 ≤ L) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖p x - p 0‖ ≤ L := by
  have z : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (a.dp t ht).hasDerivWithinAt) a.speed z hx
  rw [sub_zero,Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right (zero_le_one.trans hL) (abs_le.mpr hx))

theorem PathData.separation (a : PathData p L P) (b : PathData q L Q)
    (hL : 1 ≤ L) (dist0 : ‖p 0 - q 0‖ = R) (far : 4*L ≤ R)
    {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    R/2 ≤ ‖p x - q y‖ ∧ ‖p x - q y‖ ≤ (2*L)*R := by
  have low := a.travel hL hx
  have high := b.travel hL hy
  have dif := abs_norm_sub_norm_le (p x - q y) (p 0 - q 0)
  rw [dist0,sub_sub_sub_comm] at dif
  have err := abs_le.mp (dif.trans ((norm_sub_le _ _).trans (add_le_add low high)))
  constructor
  · linarith only [err.1,far]
  · nlinarith only [err.2,far,mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ R)]


def remoteFactor (L : ℝ) := 1000*(4*(2*L)^2)^3

theorem PathData.remote (a : PathData p L P) (b : PathData q L Q)
    (hL : 1 ≤ L) (hP : 0 ≤ P) (dist0 : ‖p 0 - q 0‖ = R) (far : 4*L ≤ R) :
    |(‖p 1 - q 1‖⁻¹ + ‖p (-1) - q 1‖⁻¹ - 2*‖p 0 - q 1‖⁻¹) -
      (‖p 1 - q 0‖⁻¹ + ‖p (-1) - q 0‖⁻¹ - 2*‖p 0 - q 0‖⁻¹)| ≤
    2*(remoteFactor L * ((R^4)⁻¹ + P*(R^3)⁻¹)) := by
  have sub : Icc (0:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc_left (by norm_num)
  have big : L ≤ 2*L := by linarith
  refine (CoulombJet.curve_distance_difference a.dp a.dv (fun t ht => b.dp t (sub ht))
    (by linarith : 0 < R) (hL.trans big) hP
    (fun _ hx _ hy => a.separation b hL dist0 far hx (sub hy))
    (fun t ht => (a.speed t ht).trans big) (fun t ht => (b.speed t (sub ht)).trans big)
    (fun t ht => (a.accel t ht).trans (mul_le_mul_of_nonneg_right big hP))).trans_eq ?_
  unfold remoteFactor
  ring

end Thomson.Competitor

