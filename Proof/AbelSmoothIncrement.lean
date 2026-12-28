module

public import AbelRestore

@[expose] public section

/-!
# Removing the apparent singularity in the inverse Abel correction

Substitution of the ordinary radius exposes the factor y in the
Jacobian. Only the product y F(y²) must extend continuously to zero.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

variable {P Q F R : ℝ → ℝ} {L : ℝ}

theorem increment_unsquare (eq : ∀ y : ℝ, 0 < y → R y = y * F (y^2))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    increment P Q F (L^2) (x^2) =
      ∫ y in Ioo x L, 2 * inverseKernel P Q (x^2) (y^2) * R y := by
  have mono : StrictMonoOn (fun y : ℝ => y^2) (Icc x L) := by
    intro y hy z _ h
    exact (sq_lt_sq₀ (hx.1.trans hy.1) ((hx.1.trans hy.1).trans h.le)).mpr h
  have image : (fun y : ℝ => y^2) '' Ioo x L = Ioo (x^2) (L^2) :=
    (continuous_id'.pow 2).continuousOn.image_Ioo_of_strictMonoOn hx.2 mono
  have deriv (y : ℝ) (_ : y ∈ Ioo x L) :
      HasDerivWithinAt (fun z : ℝ => z^2) (2*y) (Ioo x L) y := by
    apply HasDerivAt.hasDerivWithinAt
    apply ((hasDerivAt_id' y).pow 2).congr_deriv
    norm_num
  rw [increment,← image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo deriv
    (mono.injOn.mono Ioo_subset_Icc_self)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have pos := hx.1.trans_lt hy.1
  dsimp only [incIntegrand]
  rw [smul_eq_mul,abs_of_pos (by positivity : 0 < 2*y),eq _ pos]
  ring

theorem increment_smooth (cp : Continuous P) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) (cr : ContinuousOn R (Ici 0))
    (eq : ∀ y : ℝ, 0 < y → R y = y * F (y^2)) (_hl : 0 < L) :
    ContinuousOn (fun y => increment P Q F (L^2) (y^2)) (Icc 0 L) := by
  let H := fun x y => 2 * inverseKernel P Q (x^2) (y^2) * R y
  have ck : Continuous (fun p : ℝ × ℝ => inverseKernel P Q (p.1^2) (p.2^2)) :=
    (inverseKernel_cont cp cq hp).comp ((continuous_fst.pow 2).prodMk (continuous_snd.pow 2))
  have hc : ContinuousOn (Function.uncurry H) (Icc 0 L ×ˢ Icc 0 L) :=
    (continuous_const.mul ck).continuousOn.mul
      (cr.comp continuous_snd.continuousOn (fun _ h => h.2.1))
  exact (simplex_cont 0 L hc).congr (fun _ hx => increment_unsquare eq hx)

end Thomson.Email
