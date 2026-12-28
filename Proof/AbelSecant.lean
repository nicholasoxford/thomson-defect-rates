module

public import HankelPlane
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Secant averages across the diagonal

Integrating along the affine segment removes the apparent singularity
at x = y. The first derivative is controlled on every compact rectangle
by continuity of the derivative of the integrand.
-/
noncomputable section
namespace Thomson.Email
open MeasureTheory Set Filter Topology

def secantAvg (P : ℝ → ℝ) (x y : ℝ) := ∫ t in (0:ℝ)..1, P (x+t*(y-x))

def secantFirst (Q : ℝ → ℝ) (x y : ℝ) := ∫ t in (0:ℝ)..1, (1-t)*Q (x+t*(y-x))

theorem continuous_uncurry_secantAvg {P : ℝ → ℝ} (c : Continuous P) :
    Continuous (Function.uncurry (secantAvg P)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0:ℝ)) (s := fun _ : ℝ × ℝ => (1:ℝ))
    (f := fun p t => P (p.1+t*(p.2-p.1))) _ continuous_const
  unfold Function.uncurry
  fun_prop

theorem continuous_uncurry_secantFirst {Q : ℝ → ℝ} (c : Continuous Q) :
    Continuous (Function.uncurry (secantFirst Q)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0:ℝ)) (s := fun _ : ℝ × ℝ => (1:ℝ))
    (f := fun p t => (1-t)*Q (p.1+t*(p.2-p.1))) _ continuous_const
  unfold Function.uncurry
  fun_prop

theorem secantAvg_eq {U P : ℝ → ℝ} (x y : ℝ) (d : ∀ r, HasDerivAt U (P r) r)
    (c : Continuous P) : (y-x)*secantAvg P x y = U y-U x := by
  have der (t : ℝ) : HasDerivAt (fun u => U (x+u*(y-x))) ((y-x)*P (x+t*(y-x))) t := by
    have lin := ((hasDerivAt_id' t).mul_const (y-x)).const_add x
    apply ((d _).comp t lin).congr_deriv
    ring
  have cont : Continuous (fun t => (y-x)*P (x+t*(y-x))) := by fun_prop
  rw [secantAvg,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (cont.intervalIntegrable 0 1)]
  simp

theorem secantAvg_deriv {P Q : ℝ → ℝ} (x y : ℝ) (d : ∀ r, HasDerivAt P (Q r) r)
    (c : Continuous Q) :
    HasDerivAt (fun z => secantAvg P z y) (secantFirst Q x y) x := by
  let F (z t : ℝ) := P (z+t*(y-z))
  let D (z t : ℝ) := (1-t)*Q (z+t*(y-z))
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  have cf (z : ℝ) : Continuous (F z) := by unfold F; fun_prop
  have cd : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
  have der (z t : ℝ) : HasDerivAt (fun w => F w t) (D z t) z := by
    have lin := (hasDerivAt_id' z).add (((hasDerivAt_id' z).const_sub y).const_mul t)
    apply ((d _).comp z lin).congr_deriv
    unfold D
    simp only [Pi.add_apply]
    ring
  have box : IsCompact (Icc (x-1) (x+1) ×ˢ Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,bd⟩ := box.exists_bound_of_continuousOn cd.continuousOn
  have nb : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have a : Continuous (D x) := by unfold D; fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => B) nb
    (Eventually.of_forall fun z => (cf z).aestronglyMeasurable)
    ((cf x).intervalIntegrable 0 1) a.aestronglyMeasurable ?_
    intervalIntegrable_const (ae_of_all _ fun t _ z _ => der z t)).2
  filter_upwards with t ht z hz
  rw [uIoc_of_le zero_le_one] at ht
  exact bd (z,t) ⟨hz,ht.1.le,ht.2⟩

end Thomson.Email
