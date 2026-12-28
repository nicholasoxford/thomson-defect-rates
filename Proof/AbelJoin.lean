module

public import ProjectionBridge

@[expose] public section

/-!
# Filling the removable singularity at zero chord length

The continuous scalar extension is applied to the scaled distance
√(2−2t)/h. This fills the endpoint t = 1 without dividing by the chord.
-/
noncomputable section
namespace Thomson.Email
open Real Set Filter Topology

theorem join_origin {g : ℝ → ℝ} {v : ℝ} (c : ContinuousOn g (Ioi 0))
    (pole : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ici 0) ∧ ∀ y : ℝ, 0 < y → f y = g y := by
  let f (y : ℝ) := if 0 < y then g y else v
  have eq : EqOn f g (Ioi 0) := fun _ hy => ite_eq_left (mem_Ioi.mp hy)
  refine ⟨f,?_,fun _ hy => eq hy⟩
  intro y hy
  rcases (mem_Ici.mp hy).eq_or_lt with rfl|pos
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto f (𝓝[>] 0) (𝓝 (f 0))
    rw [show f 0 = v from ite_eq_right (lt_irrefl _)]
    apply pole.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (eq hx).symm
  · exact (((c.congr eq) y pos).continuousAt (Ioi_mem_nhds pos)).continuousWithinAt

theorem chord_exists {h : ℝ} {W : ℝ → ℝ} (hh : 0 < h) (c : ContinuousOn W (Ioi 0))
    {v : ℝ} (pole : Tendsto (fun y => 1/y - W y) (𝓝[>] 0) (𝓝 v)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) ∧
      ∀ d : ℝ, 0 < d → d ≤ 2 → f (1-d^2/2) = d⁻¹ - W (d/h)/h := by
  have inv : ContinuousOn (fun y : ℝ => 1/y) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hy => (mem_Ioi.mp hy).ne')
  obtain ⟨g,cg,eq⟩ := join_origin (inv.sub c) pole
  let dist (t : ℝ) := √(2-2*t)/h
  have cd : Continuous dist := by unfold dist; fun_prop
  have cc := cg.comp_continuous cd (fun _ => div_nonneg (sqrt_nonneg _) hh.le)
  refine ⟨fun t => g (dist t)/h,(cc.div_const h).continuousOn,?_⟩
  intro d hd _
  have e : dist (1-d^2/2) = d/h := by
    unfold dist
    rw [show 2-2*(1-d^2/2) = d^2 by ring,sqrt_sq hd.le]
  change g (dist (1-d^2/2))/h = _
  rw [e,eq _ (div_pos hd hh)]
  change (1/(d/h) - W (d/h))/h = _
  field_simp

end Thomson.Email
