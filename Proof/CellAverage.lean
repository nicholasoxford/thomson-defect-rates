module

public import CellStrained
public import CellGaussianTaylor

@[expose] public section

/-!
# Quadratic Gaussian control for determinant-one perturbations

Rotation by sixty degrees permutes the lattice labels. Thus each of
the three terms in the pointwise Taylor estimate has the same sum,
and the scalar error bound is summable at a slower Gaussian rate.
-/

noncomputable section
namespace Thomson.Competitor.Planar
open Real

theorem latticeTheta_measurable (g : Strain) : Measurable (latticeTheta g) := by
  unfold latticeTheta
  refine Measurable.tsum (f := fun i t => latticeGaussian g t i) fun i => ?_
  by_cases h : i = (0,0)
  · simp [latticeGaussian,h]
  · simp only [latticeGaussian,ite_eq_right h,gauss]
    fun_prop

theorem latticeTheta_nonneg (g : Strain) (t : ℝ) : 0 ≤ latticeTheta g t := by
  apply tsum_nonneg
  intro i
  unfold latticeGaussian
  split
  · exact le_rfl
  · exact exp_nonneg _

theorem latticeTheta_le {g : Strain} {t : ℝ} (hg : g.norm2 ≤ 1/16)
    (hd : g.det = 1) (ht : 0 < t) : latticeTheta g t ≤ Triangle.theta (t/2) := by
  refine hasSum_le ?_ (latticeGaussian_summable hg hd ht).hasSum
    (Triangle.summable (half_pos ht)).hasSum
  intro i
  rw [← latticeGaussian_zero]
  by_cases h : i = (0,0)
  · simp [latticeGaussian,h]
  simp only [latticeGaussian,ite_eq_right h,gauss,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left
    (quad_bounds hg (site (√(2/√3)) i)).1 (mul_pos Real.pi_pos ht).le]

private theorem quad_turn (g : Strain) (x : Vec) : quad g.turn x = quad g (rot x) := by
  dsimp [quad,Strain.turn,rot]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private theorem latticeGaussian_turn (g : Strain) (t : ℝ) (i : Index) :
    latticeGaussian g.turn t i = latticeGaussian g t (shift i) := by
  have origin : shift (0,0) = (0,0) := by simp [shift]
  have eq : shift i = (0,0) ↔ i = (0,0) := by
    rw [← origin,shift.injective.eq_iff,origin]
  simp only [latticeGaussian,eq,gauss,quad_turn,rot_site]

private theorem turn_sum {g : Strain} {t s : ℝ}
    (hs : HasSum (latticeGaussian g t) s) : HasSum (latticeGaussian g.turn t) s :=
  (shift.hasSum_iff.mpr hs).congr_fun fun i => latticeGaussian_turn g t i

theorem latticeTheta_average {g : Strain} {t : ℝ} (hg : g.norm2 ≤ 1/16)
    (hd : g.det = 1) (ht : 0 < t) :
    3*latticeTheta g t ≤ 3*Triangle.theta t + 193*g.norm2*Triangle.theta (t/4) := by
  have hs : HasSum (latticeGaussian g t) (latticeTheta g t) :=
    (latticeGaussian_summable hg hd ht).hasSum
  have h1 := (hs.add (turn_sum hs)).add (turn_sum (turn_sum hs))
  have h2 := ((Triangle.summable ht).hasSum.mul_left 3).add
    ((Triangle.summable (show 0 < t/4 by positivity)).hasSum.mul_left (193*g.norm2))
  rw [show 3*latticeTheta g t = latticeTheta g t + latticeTheta g t + latticeTheta g t by ring]
  refine hasSum_le ?_ h1 h2
  intro i
  by_cases h : i = (0,0)
  · simp [latticeGaussian,Triangle.summand,h]
  simp only [← latticeGaussian_zero,latticeGaussian,ite_eq_right h]
  exact gauss_turn_average hg hd ht.le _

end Thomson.Competitor.Planar
