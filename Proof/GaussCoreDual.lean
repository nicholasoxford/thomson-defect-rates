module

public import GaussCore
public import HankelGaussian

@[expose] public section

/-!
# The Gaussian core is integrable in radial area and self-dual

For fixed u the radial integral of r exp(-u²r²/4) equals 2/u².
It follows that the full product is integrable, including after
multiplication by the bounded angular average. Fubini therefore
reduces self-duality to the one-dimensional reciprocal identity.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter

private def row (r u : ℝ) := r * exp (-(u^2*r^2/4))

private theorem row_gauss (u r : ℝ) :
    row r u = r * exp (-(u^2/4*r^2)) := by
  rw [row,show u^2*r^2/4 = u^2/4*r^2 by ring]

private theorem row_hankel {u : ℝ} (hu : 0 < u) (s : ℝ) :
    (∫ r in Ioi (0:ℝ), Jzero (s*r) * row r u) =
      exp (-(s^2/u^2)) / (u^2/2) := by
  simp_rw [row_gauss]
  have eq := hankel_gauss (show 0 < u^2/4 by positivity) s
  rw [show 4*(u^2/4) = u^2 by ring,show 2*(u^2/4) = u^2/2 by ring] at eq
  exact eq

private theorem row_norm {u : ℝ} (hu : 0 < u) :
    (∫ r in Ioi (0:ℝ), ‖row r u‖) = 1 / (u^2/2) := by
  have eq := row_hankel hu 0
  simp only [zero_mul,Jzero_zero,one_mul,zero_pow (by decide : 2 ≠ 0),zero_div,neg_zero,
    Real.exp_zero] at eq
  refine Eq.trans ?_ eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  exact (Real.norm_eq_abs _).trans (abs_of_nonneg (by unfold row; positivity))

private theorem envelope_integrable : IntegrableOn (fun u : ℝ => 1/(u^2/2)) (Ioi 1) := by
  have eq := core_reciprocal 0
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,neg_zero,Real.exp_zero,mul_zero,
    intervalIntegral.integral_const,sub_zero,one_smul,mul_one] at eq
  by_contra bad
  rw [integral_undef bad] at eq
  norm_num at eq

private theorem row_integrable :
    Integrable (Function.uncurry row)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (1:ℝ)))) := by
  have ct : Continuous (Function.uncurry row) := by
    unfold Function.uncurry row
    fun_prop
  refine (integrable_prod_iff' ct.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with u hu
    have hp : 0 < u := zero_lt_one.trans hu
    simp only [Function.uncurry_apply_pair]
    simp_rw [row_gauss]
    exact massFinite_gauss (show 0 < u^2/4 by positivity)
  · refine Integrable.congr envelope_integrable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with u hu
    exact (row_norm (zero_lt_one.trans hu)).symm

private theorem core_row (r : ℝ) :
    r * core r = (1/√π) * (∫ u in Ioi (1:ℝ), row r u) := by
  rw [core]
  simp only [row,integral_const_mul]
  ring

theorem core_mass : massFinite core := by
  have h := row_integrable.integral_prod_left.const_mul (1/√π)
  exact h.congr (Eventually.of_forall (fun r => (core_row r).symm))

theorem core_hankel (s : ℝ) :
    hankel core s = (1/√π) * ∫ u in Ioi (1:ℝ), exp (-(s^2/u^2)) / (u^2/2) := by
  let F := fun r u => Jzero (s*r) * row r u
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (1:ℝ)))) :=
    Integrable.bdd_mul (c := 1) (f := fun p : ℝ × ℝ => Jzero (s*p.1)) row_integrable
      (Jzero_cont.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall (fun _ => Jzero_bound _))
  calc
    _ = (1/√π) * ∫ r in Ioi (0:ℝ), ∫ u in Ioi (1:ℝ), F r u := by
      rw [hankel,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      dsimp only [F]
      rw [core_row,integral_const_mul,mul_left_comm]
    _ = _ := by
      rw [integral_integral_swap hi]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact row_hankel (zero_lt_one.trans hu) s

theorem core_dual {s : ℝ} (hs : 0 < s) :
    1 - s*hankel core s = 2*s*core (2*s) := by
  rw [core_hankel]
  exact core_reflect hs

end Thomson.Email
