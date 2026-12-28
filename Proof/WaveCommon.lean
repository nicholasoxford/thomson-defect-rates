module

public import Mathlib

@[expose] public section

/-! Exponential decay on the right half-plane, pointwise and in the
supremum norm on a compact parameter space. -/
noncomputable section
namespace Thomson.Email

theorem wave_scalar {a b s : ℂ} {A C : ℝ} (ha : ‖a‖ ≤ A) (hb : b.re ≤ -1)
    (hi : |b.im| ≤ C) (hs : 0 ≤ s.re) :
    ‖a * Complex.exp (b*s)‖ ≤ A * Real.exp (-s.re + C * |s.im|) := by
  rw [norm_mul, Complex.norm_exp, Complex.mul_re]
  refine mul_le_mul ha (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ((norm_nonneg a).trans ha)
  rw [sub_eq_add_neg]
  apply add_le_add
  · simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hb hs
  · apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

theorem wave_vector {X : Type} [TopologicalSpace X] [CompactSpace X] (a b : C(X,ℂ))
    (hb : ∀ t, (b t).re ≤ -1) (F : C(X,ℂ)) (s : ℂ) (hs : 0 ≤ s.re)
    (eq : ∀ t, F t = a t * Complex.exp (b t * s)) :
    ‖F‖ ≤ ‖a‖ * Real.exp (-s.re + ‖b‖ * |s.im|) := by
  apply (F.norm_le (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mpr
  intro t
  rw [eq]
  exact wave_scalar (a.norm_coe_le_norm t) (hb t)
    ((Complex.abs_im_le_norm _).trans (b.norm_coe_le_norm t)) hs

end Thomson.Email
end

/-! Uniform bounds on unnormalized waves in the squared-radius variable. -/
noncomputable section
namespace Thomson.Email
open Real

structure WaveBound (K : ℝ → ℂ → ℂ) : Prop where
  joint : Continuous (Function.uncurry K)
  entire : ∀ u : ℝ, 1 < u → Differentiable ℂ (K u)
  uniform : ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧ ∀ u : ℝ, 1 < u → ∀ s : ℂ, 0 ≤ s.re →
    ‖K u s‖ ≤ M * exp (-s.re + C * |s.im|)

namespace WaveBound
variable {K L : ℝ → ℂ → ℂ}

private theorem combine (a : WaveBound K) (b : WaveBound L) {R : ℝ → ℂ → ℂ}
    (joint : Continuous (Function.uncurry R))
    (entire : ∀ u : ℝ, 1 < u → Differentiable ℂ (R u))
    (bound : ∀ u s, ‖R u s‖ ≤ ‖K u s‖ + ‖L u s‖) : WaveBound R := by
  obtain ⟨M,C,hm,hc,first⟩ := a.uniform
  obtain ⟨N,D,hn,_,second⟩ := b.uniform
  refine ⟨joint,entire,M+N,max C D,add_pos hm hn,hc.trans (le_max_left _ _),?_⟩
  intro u hu s hs
  rw [add_mul]
  refine (bound u s).trans (add_le_add ((first u hu s hs).trans ?_)
    ((second u hu s hs).trans ?_))
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left C D) (abs_nonneg s.im)) _)) hm.le
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_right C D) (abs_nonneg s.im)) _)) hn.le

theorem add (a : WaveBound K) (b : WaveBound L) :
    WaveBound (fun u s => K u s + L u s) :=
  combine a b (a.joint.add b.joint) (fun u hu => (a.entire u hu).add (b.entire u hu))
    (fun _ _ => norm_add_le _ _)

theorem sub (a : WaveBound K) (b : WaveBound L) :
    WaveBound (fun u s => K u s - L u s) :=
  combine a b (a.joint.sub b.joint) (fun u hu => (a.entire u hu).sub (b.entire u hu))
    (fun _ _ => norm_sub_le _ _)
end WaveBound
end Thomson.Email
end

/-! Entire spectral waves with bounded, continuously varying coefficients. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

structure BoundedSpectral (S : ℝ → C(X,ℂ) →L[ℂ] ℂ) : Prop where
  cont : Continuous S
  bounded : ∃ L : ℝ, 0 ≤ L ∧ ∀ u : ℝ, 1 < u → ‖S u‖ ≤ L

theorem BoundedSpectral.apply {S : ℝ → C(X,ℂ) →L[ℂ] ℂ}
    (hs : BoundedSpectral S) (F : ℂ → C(X,ℂ)) (a b : C(X,ℂ))
    (hd : Differentiable ℂ F) (hb : ∀ t, (b t).re ≤ -1)
    (eq : ∀ s t, F s t = a t * Complex.exp (b t * s)) :
    WaveBound (fun u s => S u (F s)) := by
  obtain ⟨L,hL,bd⟩ := hs.bounded
  refine ⟨?_,?_,1+L*‖a‖,‖b‖,by positivity,norm_nonneg _,?_⟩
  · exact (hs.cont.comp continuous_fst).clm_apply (hd.continuous.comp continuous_snd)
  · intro u _
    exact (S u).differentiable.comp hd
  intro u hu s hs'
  have e := wave_vector a b hb (F s) s hs' (eq s)
  apply ((S u).le_opNorm (F s)).trans
  apply (mul_le_mul (bd u hu) e (norm_nonneg _) hL).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le

theorem BoundedSpectral.damped {S : ℝ → C(X,ℂ) →L[ℂ] ℂ}
    (hs : BoundedSpectral S) (F : ℂ → C(X,ℂ)) (a b : C(X,ℂ)) (c : ℂ)
    (hd : Differentiable ℂ F) (hb : ∀ t, (b t + c).re ≤ -1)
    (eq : ∀ s t, F s t = a t * Complex.exp (b t * s)) :
    WaveBound (fun u s => Complex.exp (c*s) * S u (F s)) := by
  let B : C(X,ℂ) := b + ContinuousMap.const X c
  let G : ℂ → C(X,ℂ) := fun s => Complex.exp (c*s) • F s
  have d : Differentiable ℂ G :=
    ((differentiable_const c).mul differentiable_id).cexp.smul hd
  have rep (s : ℂ) (t : X) : G s t = a t * Complex.exp (B t * s) := by
    change Complex.exp (c*s) * F s t = a t * Complex.exp ((b t + c) * s)
    rw [eq,add_mul,Complex.exp_add]
    ring
  have e := hs.apply G a B d hb rep
  simpa only [G,map_smul,smul_eq_mul] using e

end Thomson.Email
end
