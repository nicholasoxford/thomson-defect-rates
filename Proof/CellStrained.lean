module

public import CellModular
public import CellKernel

@[expose] public section

/-!
# Gaussian reciprocity in a strained triangular metric

Completing the square identifies the area-preserving perturbation with
a positive diagonal scale and a shear. Restoring the omitted origin
gives the full Gaussian sum of that lattice.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real

def latticeGaussian (g : Strain) (t : ℝ) (i : Index) :=
  if i = (0,0) then (0 : ℝ) else gauss g t (site (√(2/√3)) i)

def latticeTheta (g : Strain) (t : ℝ) := ∑' i : Index, latticeGaussian g t i

theorem latticeGaussian_zero (t : ℝ) (i : Index) :
    latticeGaussian Strain.zero t i = Triangle.summand t i := by
  unfold latticeGaussian Triangle.summand gauss
  rw [quad_zero, Triangle.site_sq, ← mul_assoc]

theorem latticeTheta_zero : latticeTheta Strain.zero = Triangle.theta := by
  funext t
  rw [latticeTheta, Triangle.theta_eq]
  exact tsum_congr (latticeGaussian_zero t)

private def diagonal (g : Strain) := (2/√3) * (1 + g.a)
private def shear (g : Strain) := 1/2 + √3 * g.b / (2 * (1 + g.a))

private theorem first_pos {g : Strain} (hg : g.norm2 ≤ 1/16) : 0 < 1 + g.a := by
  unfold Strain.norm2 at hg
  nlinarith only [hg, sq_nonneg g.b, sq_nonneg g.c, sq_nonneg (1 + g.a)]

private theorem diagonal_pos {g : Strain} (hg : g.norm2 ≤ 1/16) : 0 < diagonal g :=
  mul_pos (by positivity) (first_pos hg)

private theorem complete_square {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (i : Index) :
    quad g (site (√(2/√3)) i) =
      diagonal g * ((i.1:ℝ) + shear g * i.2)^2 + (i.2:ℝ)^2 / diagonal g := by
  let x := site (√(2/√3)) i
  have hp := first_pos hg
  have q : (1+g.a) * quad g x = ((1+g.a)*x.1 + g.b*x.2)^2 + x.2^2 := by
    unfold quad
    unfold Strain.det at hd
    linear_combination x.2^2 * hd
  have h1 : (1+g.a)*x.1 + g.b*x.2 = √(2/√3) * (1+g.a) * ((i.1:ℝ) + shear g * i.2) := by
    dsimp [x,site,shear]
    field_simp
    ring
  have h2 : x.2^2 = (i.2:ℝ)^2 / (2/√3) := by
    dsimp [x,site]
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  apply mul_left_cancel₀ hp.ne'
  rw [q,h1,h2,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  unfold diagonal
  field_simp

private theorem sheared_lattice {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1) (t : ℝ)
    (i : Index) : Triangle.sheared (diagonal g) (shear g) t i =
      latticeGaussian g t i + (if i = (0,0) then 1 else 0) := by
  by_cases hi : i = (0,0)
  · simp [hi,latticeGaussian,Triangle.sheared]
  · simp only [latticeGaussian,ite_eq_right hi,add_zero,gauss,complete_square hg hd,
      Triangle.sheared]

private theorem latticeGaussian_sum {g : Strain} {t : ℝ} (hg : g.norm2 ≤ 1/16)
    (hd : g.det = 1) (ht : 0 < t) :
    HasSum (latticeGaussian g t) (Triangle.thetaFull (diagonal g) (shear g) t - 1) := by
  have h := (Triangle.sheared_summable (diagonal_pos hg) (shear g) ht).hasSum
  refine (h.sub (hasSum_ite_eq ((0,0) : Index) (1:ℝ))).congr_fun fun i => ?_
  rw [sheared_lattice hg hd,add_sub_cancel_right]

theorem latticeGaussian_summable {g : Strain} {t : ℝ} (hg : g.norm2 ≤ 1/16)
    (hd : g.det = 1) (ht : 0 < t) : Summable (latticeGaussian g t) :=
  (latticeGaussian_sum hg hd ht).summable

theorem latticeTheta_modular {g : Strain} {t : ℝ} (hg : g.norm2 ≤ 1/16)
    (hd : g.det = 1) (ht : 0 < t) :
    latticeTheta g t + 1 = (latticeTheta g (1/t) + 1) / t := by
  rw [latticeTheta,latticeTheta,(latticeGaussian_sum hg hd ht).tsum_eq,
    (latticeGaussian_sum hg hd (one_div_pos.mpr ht)).tsum_eq,
    sub_add_cancel,sub_add_cancel]
  exact Triangle.modular_full (diagonal_pos hg) _ ht

end Thomson.Competitor.Planar
