module

public import GeoGnomonic

@[expose] public section

/-!
# Derivative of the gnomonic chart

The derivative is orthogonal projection onto the tangent plane divided
by the affine radius. Its squared length lies between the Euclidean
squared length and that length times 1−2|x|². The two oriented coordinate
vectors retain their orientation.
-/
noncomputable section
namespace Thomson.DyadicGeo.Gnomonic
open DiskMoment SourceKernel
open scoped RealInnerProductSpace

variable {o : Center} (F : Gnomonic o)

def chart (x : Plane) : Point := (F.sky x).val

theorem chart_smooth (x : Plane) : ContDiffAt ℝ 2 F.chart x := by
  have h : ContDiffAt ℝ 2 F.affine x := contDiffAt_const.add F.lift.contDiff.contDiffAt
  exact (normal_smooth (F.affine_pos x)).comp x h

theorem chart_diff (x : Plane) : DifferentiableAt ℝ F.chart x :=
  (F.chart_smooth x).differentiableAt (by norm_num)

theorem chart_deriv (x v : Plane) :
    fderiv ℝ F.chart x v = ‖F.affine x‖⁻¹ • F.lift v +
      (-(‖F.affine x‖⁻¹)^3 * ⟪F.affine x,F.lift v⟫) • F.affine x := by
  have da : HasFDerivAt F.affine F.lift x := F.lift.hasFDerivAt.const_add _
  have dn := (normal_smooth (F.affine_pos x)).differentiableAt (by norm_num)
  change fderiv ℝ (normalizeRay ∘ F.affine) x v = _
  rw [(dn.hasFDerivAt.comp x da).fderiv,ContinuousLinearMap.comp_apply,
    normal_first (F.affine_pos x)]

theorem chart_proj (x v : Plane) :
    ‖F.affine x‖ • fderiv ℝ F.chart x v =
      F.lift v - ⟪F.chart x,F.lift v⟫ • F.chart x := by
  have nz := (F.affine_pos x).ne'
  rw [chart_deriv,smul_add,smul_smul,mul_inv_cancel₀ nz,one_smul,smul_smul,sub_eq_add_neg]
  change F.lift v + _ = F.lift v +
    -(⟪‖F.affine x‖⁻¹ • F.affine x,F.lift v⟫ • (‖F.affine x‖⁻¹ • F.affine x))
  rw [real_inner_smul_left,smul_smul,← neg_smul]
  congr 2
  field_simp

theorem chart_tangent (x v : Plane) : ⟪F.chart x,fderiv ℝ F.chart x v⟫ = 0 := by
  have unit : ‖F.chart x‖ = 1 := (F.sky x).property
  apply mul_left_cancel₀ (F.affine_pos x).ne'
  rw [mul_zero,← real_inner_smul_right,F.chart_proj,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit,one_pow,mul_one,sub_self]

theorem chart_energy (x v : Plane) :
    (1 + DiskMoment.sq x) * ‖fderiv ℝ F.chart x v‖^2 +
      ⟪F.chart x,F.lift v⟫^2 = DiskMoment.sq v := by
  have unit : ‖F.chart x‖ = 1 := (F.sky x).property
  rw [← F.affine_sq,← mul_pow,← Real.norm_of_nonneg (norm_nonneg (F.affine x)),
    ← norm_smul,F.chart_proj,norm_sub_sq_real,real_inner_smul_right,real_inner_comm (F.chart x),
    norm_smul,Real.norm_eq_abs,unit,F.lift_sq,mul_one,sq_abs]
  ring

theorem chart_metric (x v : Plane) :
    (1-2*DiskMoment.sq x)*DiskMoment.sq v ≤ ‖fderiv ℝ F.chart x v‖^2 ∧
      ‖fderiv ℝ F.chart x v‖^2 ≤ DiskMoment.sq v := by
  have sx : 0 ≤ DiskMoment.sq x := by rw [← F.lift_sq]; exact sq_nonneg _
  have upper : ‖fderiv ℝ F.chart x v‖^2 ≤ DiskMoment.sq v := by
    linarith only [F.chart_energy x v,mul_nonneg sx (sq_nonneg (‖fderiv ℝ F.chart x v‖)),
      sq_nonneg ⟪F.chart x,F.lift v⟫]
  refine ⟨?_,upper⟩
  have bound : |⟪F.chart x,F.lift v⟫| ≤ ‖F.lift x‖*‖F.lift v‖ := by
    change |⟪‖F.affine x‖⁻¹ • F.affine x,F.lift v⟫| ≤ _
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr (F.affine_pos x)),affine,
      inner_add_left,F.lift_tangent,zero_add]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
      (F.affine_ge x))).trans (abs_real_inner_le_norm _ _)
  have b := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs,mul_pow,F.lift_sq,F.lift_sq] at b
  linarith only [F.chart_energy x v,b,mul_le_mul_of_nonneg_left upper sx]

theorem chart_orientation (x : Plane) :
    0 < orientedVolume (F.chart x) (fderiv ℝ F.chart x (1,0)) (fderiv ℝ F.chart x (0,1)) := by
  have e : F.lift (1,0) = F.e := by simp [lift_apply]
  have f : F.lift (0,1) = F.f := by simp [lift_apply]
  have pos : 0 < orientedVolume (F.affine x) F.e F.f := by
    rw [affine,lift_apply,volume_add₁,volume_add₁,volume_smul₁,volume_smul₁,
      volume_zero₁₂,volume_zero₁₃,mul_zero,mul_zero,add_zero,add_zero]
    exact F.orient
  rw [chart_deriv,chart_deriv,e,f]
  change 0 < orientedVolume (‖F.affine x‖⁻¹ • F.affine x) _ _
  rw [volume_lift]
  exact mul_pos (pow_pos (inv_pos.mpr (F.affine_pos x)) 3) pos

end Thomson.DyadicGeo.Gnomonic
