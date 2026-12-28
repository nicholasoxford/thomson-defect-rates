module

public import AtlasDiskTaylor

@[expose] public section

/-! # From a single Hessian bound to the two velocity estimates -/
noncomputable section
namespace Thomson.Competitor
open Real Planar Filter Topology Set Metric MeasureTheory

namespace DiskTaylor
variable {F : Vec → Point} {d H L : ℝ} {v : Index} {x y : Vec}

theorem admissible {R : ℝ}
    (upper : R ≤ d/131072) : 2*R ≤ d/65536 := by linarith only [upper]

theorem range (t : DiskTaylor F d H L) {R : ℝ} (upper : R ≤ d/131072) :
    L*(d^2)⁻¹*R ≤ 1/12 := by
  have p := t.pos
  have l : 0 ≤ L := by linarith only [t.size]
  have sl : L ≤ d := by linarith only [t.deep,l]
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos p)]
  linarith only [mul_le_mul_of_nonneg_left upper l,mul_le_mul_of_nonneg_right sl p.le,sq_nonneg d]

theorem offset (t : DiskTaylor F d H L)
    (upper : nodeRadius v ≤ d/131072) :
    ‖F 0-F (node v)+fderiv ℝ F 0 (node v)‖ ≤ (L/3)*(d^2)⁻¹*(nodeRadius v)^2 := by
  have p := t.pos
  have h := nodeRadius_nonneg v
  have a := t.diff_error (show nodeRadius v ≤ d/65536 by linarith only [upper,p])
    (show ‖(0:Vec)‖ ≤ nodeRadius v by rw [norm_zero]; exact h) (node_norm v)
  rw [zero_sub,map_neg,sub_neg_eq_add,norm_neg] at a
  have k := t.nonneg
  refine a.trans ((mul_le_mul_of_nonneg_left (node_norm v)
    (by positivity : 0 ≤ H/d^2*nodeRadius v)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [t.cost,k] : H ≤ L/3) (by positivity : 0 ≤ (d^2)⁻¹)) (sq_nonneg _))
  rw [div_eq_mul_inv,mul_assoc (H * _),pow_two (nodeRadius v)]


theorem velocity (t : DiskTaylor F d H L) {R : ℝ} {p : ℝ → Point} {u : Vec}
    (large : 12*L < R) (upper : R ≤ d/131072) (hu : ‖u‖ ≤ R)
    (hx : ‖x‖ ≤ 2) (same : ∀ s : ℝ, ‖s • x‖ ≤ 3 → p s = F (u+s • x))
    {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    ‖deriv p s - fderiv ℝ F 0 x‖ ≤ (L/3)*(d^2)⁻¹*R := by
  have hR : 2 ≤ R := by linarith only [large,t.size]
  have hr : 0 ≤ R := by linarith only [hR]
  have arg : ‖s • x‖ ≤ 2 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hs)).trans hx
  have uv : ‖u+s • x‖ ≤ 2*R :=
    (norm_add_le _ _).trans (by linarith only [arg,hu,hR])
  have fit := uv.trans (admissible upper)
  have path : HasDerivAt (fun r : ℝ => u+r • x) x s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const x).const_add u
  have ev : p =ᶠ[𝓝 s] fun r => F (u+r • x) := by
    have c : Continuous (fun r : ℝ => ‖r • x‖) := (continuous_id'.smul continuous_const).norm
    filter_upwards [c.continuousAt.eventually
      (gt_mem_nhds (arg.trans_lt (by norm_num : (2:ℝ) < 3)))] with r h
    exact same r (le_of_lt h)
  rw [(((t.diff _ fit).hasFDerivAt.comp_hasDerivAt s path).congr_of_eventuallyEq ev).deriv]
  have nn := t.nonneg
  have b := (t.slope fit).trans (mul_le_mul_of_nonneg_left uv (by positivity))
  refine (ContinuousLinearMap.le_opNorm (fderiv ℝ F (u+s • x) - fderiv ℝ F 0) x).trans ?_
  apply (mul_le_mul b hx (norm_nonneg _) (by positivity)).trans
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right
    (show 4*H ≤ L/3 by linarith only [nn,t.cost]) (by positivity : 0 ≤ (d^2)⁻¹*R)]

end DiskTaylor
end Thomson.Competitor

