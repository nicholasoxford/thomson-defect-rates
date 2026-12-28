module

public import GeoBumpScale

@[expose] public section

/-! # The cap derivative estimates with their exact radius powers -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open Filter Topology MeasureTheory Spherical RoundCenter
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem support {r : ℝ} (hr : 0 < r) {p : Point} (w v : Point) {q : Center}
    (out : r < dist p q.val) :
    bump r (p-q.val) = 0 ∧ first (bump r) p v q = 0 ∧ second (bump r) p w v q = 0 := by
  rw [dist_eq_norm] at out
  have off : bump r =ᶠ[𝓝 (p-q.val)] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds out)] with y hy
    exact bump_zero hr (le_of_lt hy)
  unfold second first
  rw [off.eq_of_nhds,off.fderiv_eq,(off.fderiv (𝕜 := ℝ)).fderiv_eq]
  simp

theorem tangent_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ (p : Center) (w v : Point),
      ‖w‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ q : Center,
      |first (bump r) p.val v q| ≤ C/r^3 ∧ |second (bump r) p.val w v q| ≤ C/r^4 := by
  obtain ⟨A,ha,b⟩ := ambient_bounds
  refine ⟨2*A, by positivity,?_⟩
  intro r hr rs p w v hw hv q
  obtain ⟨a,b'⟩ := b hr (p.val-q.val)
  have ax (x : Point) (hx : ‖x‖ ≤ 1) : |first (bump r) p.val x q| ≤ A/r^3 := by
    rw [first, ←Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans a)

  constructor
  · exact (ax v hv).trans (div_le_div_of_nonneg_right (by linarith only [ha]) (by positivity))
  have bx : |fderiv ℝ (fderiv ℝ (bump r)) (p.val-q.val) w v| ≤ A/r^4 := by
    rw [← Real.norm_eq_abs]
    apply (ContinuousLinearMap.le_opNorm _ v).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hv).trans
    exact b' w hw
  have cv : |⟪w,v⟫| ≤ 1 := (abs_real_inner_le_norm w v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hw)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have c := (mul_le_of_le_one_left (abs_nonneg (first (bump r) p.val p.val q)) cv).trans
    (ax _ p.property.le)
  have t : A/r^3 ≤ A/r^4 := div_le_div_of_nonneg_left ha.le (by positivity)
    (by rw [show r^4 = r^3*r from pow_succ r 3]; exact mul_le_of_le_one_right (by positivity) rs)
  exact (add_le_add bx (c.trans t)).trans_eq (by ring)

end Thomson.DyadicGeo.SourceKernel

