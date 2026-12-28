module

public import DyadicGeoCover
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-! Small chord caps are continuous images of convex subsets of the unit ball. -/
noncomputable section
namespace Thomson.DyadicGeo

theorem small_cap_connected (v : Center) {r : ℝ} (hr : 0 ≤ r) (small : r ≤ 1) :
    IsPreconnected {q : Center | dist v.val q.val ≤ r} := by
  let b := 1 - r^2/2
  have bp : 0 < b := by
    unfold b
    linarith only [pow_le_pow_left₀ hr small 2]
  have threshold (q : Center) : dist v.val q.val ≤ r ↔ b ≤ inner ℝ v.val q.val := by
    rw [← sq_le_sq₀ dist_nonneg hr, CapLip.dist_sq]
    unfold b
    constructor <;> intro h <;> linarith only [h]
  let S := {x : Point | ‖x‖ ≤ 1 ∧ b ≤ inner ℝ v.val x}
  have cv : Convex ℝ S := by
    intro x hx y hy a c ha hc ac
    constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
      linarith only [ac, mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hc]
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith only [congrArg (fun t => t*b) ac, mul_le_mul_of_nonneg_left hx.2 ha,
        mul_le_mul_of_nonneg_left hy.2 hc]
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp cv.isPreconnected
  have pos (x : S) : 0 < ‖x.val‖ := by
    apply norm_pos_iff.mpr
    intro h
    have bad : b ≤ inner ℝ v.val x.val := x.property.2
    rw [h, inner_zero_right] at bad
    exact bp.not_ge bad
  have unit (x : S) : ‖‖x.val‖⁻¹ • x.val‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pos x).le), inv_mul_cancel₀ (pos x).ne']
  let F : S → Center := fun x => ⟨‖x.val‖⁻¹ • x.val,unit x⟩
  have cf : Continuous F := by
    have c : Continuous (fun x : S => ‖x.val‖⁻¹) :=
      continuous_subtype_val.norm.inv₀ (fun x => (pos x).ne')
    exact (c.smul continuous_subtype_val).subtype_mk unit
  have eq : {q : Center | dist v.val q.val ≤ r} = Set.range F := by
    ext q
    rw [Set.mem_ofPred_eq, threshold]
    constructor
    · intro h
      refine ⟨⟨q.val,q.property.le,h⟩, Subtype.ext ?_⟩
      change ‖q.val‖⁻¹ • q.val = q.val
      rw [q.property, inv_one, one_smul]
    · rintro ⟨x,rfl⟩
      change b ≤ inner ℝ v.val (‖x.val‖⁻¹ • x.val)
      rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ (pos x)]
      exact (mul_le_of_le_one_right bp.le x.property.1).trans x.property.2
  rw [eq]
  exact isPreconnected_range cf

end Thomson.DyadicGeo
