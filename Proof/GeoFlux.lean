module

public import GeoForms
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Testing angular divergence against an antiderivative of height

This calculation recovers a cap identity by continuous scalar tests in
the height parameter. There is no need to differentiate a cap indicator.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real Filter Set Spherical MeasureTheory RoundCenter
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem height_c1 (z : Center) : SpinC1 (height z) :=
  (regular_zonal 1 z).toC1

def prim (g : ℝ → ℝ) (u : ℝ) := ∫ s in (-1:ℝ)..u, g s

variable {g : ℝ → ℝ}

theorem prim_deriv (cg : Continuous g) (u : ℝ) : HasDerivAt (prim g) (g u) u :=
  intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
    cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt

theorem prim_spin (z : Center) (cg : Continuous g) (a : Fin 3) (p : Center) :
    HasDerivAt (fun t => prim g (height z (act (spin a t) p)))
      (g (height z p) * rotD a (height z) p) 0 := by
  have d := (prim_deriv cg (height z (act (spin a 0) p))).comp 0 ((height_c1 z).deriv a p)
  rw [spin_zero] at d
  exact d

theorem rotD_prim (z : Center) (cg : Continuous g) (a : Fin 3) (p : Center) :
    rotD a (prim g ∘ height z) p = g (height z p) * rotD a (height z) p :=
  (prim_spin z cg a p).deriv

theorem prim_c1 (z : Center) (cg : Continuous g) : SpinC1 (prim g ∘ height z) := by
  have c : Continuous (prim g) := continuous_iff_continuousAt.mpr
    fun u => (prim_deriv cg u).continuousAt
  refine ⟨c.comp (height_cont z),?_,?_⟩
  · intro a
    exact Continuous.congr ((cg.comp (height_cont z)).mul ((height_c1 z).cont_rotD a))
      (fun p => (rotD_prim z cg a p).symm)
  · intro a p
    rw [rotD_prim z cg]
    exact prim_spin z cg a p

def heightFlux (z : Center) (V : AngularVector) (p : Center) :=
  ∑ a, V a p * rotD a (height z) p

variable {V : AngularVector}

theorem flux_cont (z : Center) (cv : ∀ a, SpinC1 (V a)) : Continuous (heightFlux z V) :=
  continuous_finsetSum _ fun a _ => (cv a).cont.mul ((height_c1 z).cont_rotD a)


theorem flux_test (z : Center) (cv : ∀ a, SpinC1 (V a)) (cg : Continuous g) :
    (∫ p, negDiv V p * prim g (height z p) ∂round) =
      ∫ p, heightFlux z V p * g (height z p) ∂round := by
  have cp := prim_c1 z cg
  have int₁ (a : Fin 3) : Integrable (fun p => rotD a (V a) p * prim g (height z p)) round :=
    integrable (((cv a).cont_rotD a).mul cp.cont)
  have int₂ (a : Fin 3) : Integrable
      (fun p => V a p * rotD a (height z) p * g (height z p)) round :=
    integrable (((cv a).cont.mul ((height_c1 z).cont_rotD a)).mul (cg.comp (height_cont z)))
  simp only [negDiv,neg_mul,heightFlux,Finset.sum_mul,integral_neg]
  rw [integral_finsetSum _ (fun a _ => int₁ a), ← Finset.sum_neg_distrib,
    integral_finsetSum _ (fun a _ => int₂ a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have eq := (cv a).pair cp a
  simp only [Function.comp_apply] at eq
  rw [eq,neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [rotD_prim z cg]
  ring

theorem continuous_pair_unique {f k : ℝ → ℝ} (cf : Continuous f) (ck : Continuous k)
    (eq : ∀ w : ℝ → ℝ, Continuous w →
      (∫ h in (-1:ℝ)..1, f h * w h) = ∫ h in (-1:ℝ)..1, k h * w h)
    {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) : f c = k c := by
  by_contra ne
  have m := cf.sub ck
  have pos : 0 < ∫ h in (-1:ℝ)..1, (f h-k h)^2 :=
    intervalIntegral.integral_pos (by norm_num) (m.pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨c,hc,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)⟩
  have e := sub_eq_zero.mpr (eq _ m)
  have i₁ : IntervalIntegrable (fun h => f h * (f-k) h) volume (-1) 1 :=
    (cf.mul m).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun h => k h * (f-k) h) volume (-1) 1 :=
    (ck.mul m).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub i₁ i₂] at e
  simp only [Pi.sub_apply,← sub_mul,← sq] at e
  exact pos.ne' e

end Thomson.DyadicGeo

