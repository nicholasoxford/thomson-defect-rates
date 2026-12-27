module

public import SphericalCrystallization.External.Triangular.Envelope.TargetEnvelope
public import SphericalCrystallization.External.Triangular.Certificate.ParamActual

/-! The infinite interpolation target varies continuously in the ℓ¹ norm.
Group the two coordinates at each node before applying the summable
envelope. This controls the distance to any fixed target uniformly in
the varying parameter. -/
@[expose] public section
noncomputable section
namespace OAI.AtomicTriangular.Construction
open scoped BigOperators Topology lp
open OAI.AtomicTriangular.L1Kernel

variable {X : Type*} [TopologicalSpace X] {z : X → ℝ}

theorem gaussianTarget_continuous_of_pos (cz : Continuous z) (hz : ∀ u, 0 < z u)
    (v : ℝ) (n : ℤ) (d : Fin 2) :
    Continuous (fun u => gaussianTarget v (z u) n d) := by
  have div : Continuous (fun u => (1-(n:ℝ))/z u) :=
    continuous_const.div cz (fun u => (hz u).ne')
  have factor : Continuous (fun u =>
      if d.val = 0 then z u else -1 + (Real.pi*(v-h)-D n)*z u) := by
    by_cases hd : d.val = 0
    · simp only [ite_eq_left hd]
      exact cz
    · simp only [ite_eq_right hd]
      exact continuous_const.add (continuous_const.mul cz)
  have exponential : Continuous (fun u =>
      Real.exp (Real.pi*(v-h)*n + (1-(n:ℝ))/z u)) :=
    Real.continuous_exp.comp (continuous_const.add div)
  exact (exponential.const_mul (Q 1 / Q n)).mul factor

/-- Continuity in the target space for any continuous admissible path. -/
theorem tailTarget_continuous_of_bounds (cz : Continuous z) (hz : ∀ u, 0 < z u)
    (hzB : ∀ u, z u ≤ Z) :
    Continuous (fun u => tailTarget (z u) (hz u) (hzB u)) := by
  let T := fun u => tailTarget (z u) (hz u) (hzB u)
  change Continuous T
  apply continuous_iff_continuousAt.mpr
  intro a
  let G (n : TailNode) (u : X) (d : Fin 2) := gaussianTarget h (z u) n.val.val d
  let Δ (n : TailNode) (u : X) := ∑ d : Fin 2, |G n u d - G n a d|
  have deq (u : X) : dist (T u) (T a) = ∑' n, Δ n u := by
    rw [dist_eq_norm, l1_norm, (l1_summable (T u - T a)).tsum_prod]
    apply tsum_congr
    intro n
    exact tsum_fintype (fun d : Fin 2 => |G n u d - G n a d|)
  have cd (n : TailNode) : Continuous (Δ n) := by
    unfold Δ
    exact continuous_finsetSum _ fun d _ =>
      ((gaussianTarget_continuous_of_pos cz hz h n.val.val d).sub continuous_const).abs
  have bound (n : TailNode) (u : X) : (∑ d : Fin 2, |G n u d|) ≤ targetEnvelope h n.val.val :=
    gaussianTarget_pair_bound (hz u) (hzB u) h n.val (by have := n.val.property.1; omega)
  have major (n : TailNode) (u : X) :
      ‖Δ n u‖ ≤ targetEnvelope h n.val.val + targetEnvelope h n.val.val := by
    have nn : 0 ≤ Δ n u := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg nn]
    refine le_trans ?_ (add_le_add (bound n u) (bound n a))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ => abs_sub (G n u d) (G n a d)
  have c : Continuous (fun u => dist (T u) (T a)) := by
    simp_rw [deq]
    exact continuous_tsum cd (summable_targetEnvelope.add summable_targetEnvelope) major
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [dist_self] using (c.continuousAt (x := a)).tendsto

theorem gaussianZ_clamp_bounds (u : ℝ) :
    0 < gaussianZ ((max 1 u)^2) ∧ gaussianZ ((max 1 u)^2) < Z :=
  gaussianZ_bounds (one_le_pow₀ (le_max_left 1 u))

theorem gaussianZ_clamp_continuous : Continuous (fun u : ℝ => gaussianZ ((max 1 u)^2)) := by
  unfold gaussianZ
  refine continuous_const.div (by fun_prop) ?_
  intro u
  exact (one_div_pos.mp (gaussianZ_clamp_bounds u).1).ne'

/-- The tail target uses the fixed damping h at every node. -/
theorem tailTarget_continuous :
    Continuous (fun u : ℝ => tailTarget (gaussianZ ((max 1 u)^2))
      (gaussianZ_clamp_bounds u).1 (gaussianZ_clamp_bounds u).2.le) :=
  tailTarget_continuous_of_bounds gaussianZ_clamp_continuous
    (fun u => (gaussianZ_clamp_bounds u).1) (fun u => (gaussianZ_clamp_bounds u).2.le)

end OAI.AtomicTriangular.Construction
