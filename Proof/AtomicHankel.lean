module

public import AtomicProfile
public import HankelGaussian

@[expose] public section

/-!
# Integrating the parameter-dependent radial perturbation

The separate Gaussian envelope and integrable parameter factor dominate
the product integral. This permits the change of order on the whole
positive half-line, even at frequency zero.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter
variable {D : ℝ → ℝ → ℝ}

theorem SpatialData.parameter (h : SpatialData D) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun u => D u r) (Ioi 1) := by
  obtain ⟨ct,M,c,_,hm,bd⟩ := h
  have hc : Continuous (fun u => D u r) := ct.comp (continuous_id'.prodMk continuous_const)
  refine (Integrable.mul_const hm (exp (-(c*r^2)))).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with u hu
  exact (Real.norm_eq_abs _).le.trans (bd u hu r hr)

theorem SpatialData.product (h : SpatialData D) :
    Integrable (fun p : ℝ × ℝ => p.1 * D p.2 p.1)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (1:ℝ)))) := by
  obtain ⟨ct,M,c,hc,hm,bd⟩ := h
  have radial := massFinite_gauss hc
  unfold massFinite IntegrableOn at radial
  unfold IntegrableOn at hm
  have major := radial.mul_prod hm
  have cont : Continuous (fun p : ℝ × ℝ => p.1 * D p.2 p.1) :=
    continuous_fst.mul (ct.comp (continuous_snd.prodMk continuous_fst))
  refine major.mono' cont.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  have pos : 0 < p.1 := hp.1
  change ‖p.1 * D p.2 p.1‖ ≤ p.1 * exp (-(c*p.1^2)) * M p.2
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos pos,mul_assoc,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (bd p.2 hp.2 _ pos.le) pos.le

theorem SpatialData.mass (h : SpatialData D) : massFinite (perturb D) := by
  have hi := h.product.integral_prod_left.const_mul (1/√π)
  refine hi.congr (Eventually.of_forall fun r => ?_)
  dsimp only [perturb]
  rw [integral_const_mul,mul_left_comm]

theorem SpatialData.transform (h : SpatialData D) (s : ℝ) :
    hankel (perturb D) s = (1/√π) * ∫ u in Ioi (1:ℝ), hankel (D u) s := by
  let F := fun r u => Jzero (s*r) * (r * D u r)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (1:ℝ)))) :=
    Integrable.bdd_mul (c := 1) (f := fun p : ℝ × ℝ => Jzero (s*p.1)) h.product
      (Jzero_cont.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall (fun _ => Jzero_bound _))
  calc
    _ = (1/√π) * ∫ r in Ioi (0:ℝ), ∫ u in Ioi (1:ℝ), F r u := by
      rw [hankel,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      dsimp only [F,perturb]
      rw [integral_const_mul,integral_const_mul]
      ring
    _ = _ := by
      rw [integral_integral_swap hi]
      rfl

theorem AtomicProfile.reflection (A : AtomicProfile) (s : ℝ) (hs : 0 ≤ s) :
    hankel (perturb A.D) s = -2 * perturb A.D (2*s) := by
  rw [A.spatial.transform,perturb,mul_left_comm (-2),← integral_const_mul (-2)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => A.eigen u hu s hs)

end Thomson.Email
