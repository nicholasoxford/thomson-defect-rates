module

public import HankelPlane

@[expose] public section

/-!
# Continuity of a moving Abel row

The substitution s = t + z² removes the singularity. Projecting both
arguments onto the closed interval gives a continuous extension with
the same integrals, including at the upper endpoint.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set

def halfRow (b : ℝ) (G : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ s in Ioo t b, (√(s-t))⁻¹ * G t s

variable {a b t : ℝ} {G : ℝ → ℝ → ℝ}

namespace HalfRow

private theorem mono (t b : ℝ) :
    StrictMonoOn (fun z => t+z^2) (Icc 0 (√(b-t))) := by
  intro x hx y _ hxy
  exact add_lt_add_right (pow_lt_pow_left₀ hxy hx.1 (by decide : 2 ≠ 0)) t

private theorem image (ht : t ≤ b) :
    (fun z => t+z^2) '' Ioo 0 (√(b-t)) = Ioo t b := by
  have ct : Continuous (fun z : ℝ => t+z^2) := by fun_prop
  simpa [sq_sqrt (sub_nonneg.mpr ht)] using
    ct.continuousOn.image_Ioo_of_strictMonoOn (sqrt_nonneg _) (mono t b)

private theorem deriv (t b z : ℝ) (_ : z ∈ Ioo 0 (√(b-t))) :
    HasDerivWithinAt (fun z => t+z^2) (2*z) (Ioo 0 (√(b-t))) z := by
  apply HasDerivAt.hasDerivWithinAt
  apply (((hasDerivAt_id' z).pow 2).const_add t).congr_deriv
  norm_num

private theorem cancel (t b : ℝ) (G : ℝ → ℝ → ℝ) :
    EqOn (fun z => |2*z| • ((√(t+z^2-t))⁻¹ * G t (t+z^2)))
      (fun z => 2 * G t (t+z^2)) (Ioo 0 (√(b-t))) := by
  intro z hz
  have hp := hz.1
  dsimp only
  rw [smul_eq_mul,add_sub_cancel_left,sqrt_sq hp.le,abs_of_pos (by positivity)]
  field_simp

private theorem within (ht : t ∈ Icc a b) {z : ℝ} (hz : z ∈ Icc 0 (√(b-t))) :
    t+z^2 ∈ Icc a b := by
  have h := pow_le_pow_left₀ hz.1 hz.2 2
  rw [sq_sqrt (sub_nonneg.mpr ht.2)] at h
  exact ⟨ht.1.trans (le_add_of_nonneg_right (sq_nonneg z)),by linarith⟩

end HalfRow

theorem halfRow_change (ht : t ≤ b) (G : ℝ → ℝ → ℝ) :
    halfRow b G t = 2 * ∫ z in (0:ℝ)..√(b-t), G t (t+z^2) := by
  rw [halfRow,← HalfRow.image ht,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (HalfRow.deriv t b) ((HalfRow.mono t b).injOn.mono Ioo_subset_Icc_self),
    intervalIntegral.integral_of_le (sqrt_nonneg _),← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (HalfRow.cancel t b G)

theorem halfRow_integrable
    (c : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) (ht : t ∈ Icc a b) :
    IntegrableOn (fun s => (√(s-t))⁻¹ * G t s) (Ioo t b) := by
  rw [← HalfRow.image ht.2,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (HalfRow.deriv t b) ((HalfRow.mono t b).injOn.mono Ioo_subset_Icc_self)]
  have ct : ContinuousOn (fun z => G t (t+z^2)) (Icc 0 (√(b-t))) :=
    c.comp (f := fun z => (t,t+z^2)) (by fun_prop)
      (fun _ hz => ⟨ht,HalfRow.within ht hz⟩)
  exact ((continuousOn_const.mul ct).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (HalfRow.cancel t b G).symm measurableSet_Ioo

theorem halfRow_continuous
    (c : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (halfRow b G) (Icc a b) := by
  rcases le_or_gt a b with hab|hba
  · let p (x : ℝ) := min b (max a x)
    have pm (x : ℝ) : p x ∈ Icc a b := ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩
    have pe {x : ℝ} (hx : x ∈ Icc a b) : p x = x := by
      rw [show p x = min b (max a x) from rfl,max_eq_right hx.1,min_eq_right hx.2]
    let H (x z : ℝ) := G (p x) (p (x+z^2))
    have ch : Continuous (Function.uncurry H) := by
      exact c.comp_continuous (f := fun v : ℝ × ℝ => (p v.1,p (v.1+v.2^2)))
        (by unfold p; fun_prop) (fun v => ⟨pm _,pm _⟩)
    have ci : Continuous (fun x => ∫ z in (0:ℝ)..√(b-x), H x z) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ch (by fun_prop)
    apply ((continuous_const (y := (2:ℝ))).mul ci).continuousOn.congr
    intro x hx
    rw [halfRow_change hx.2]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (sqrt_nonneg _)]
    intro z hz
    dsimp only [H]
    rw [pe hx,pe (HalfRow.within hx hz)]
  · rw [Icc_eq_empty_of_lt hba]
    exact continuousOn_empty _

end Thomson.Email
