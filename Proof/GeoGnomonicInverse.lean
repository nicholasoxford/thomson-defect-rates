module

public import GeoGnomonicBounds
public import GeoGreenBlend

@[expose] public section

/-!
# The inverse chart on a cap

The chart image of the open coordinate disk of radius R contains the
closed chord cap of radius R/2, provided 0 < R ≤ 1.
-/
noncomputable section
namespace Thomson.DyadicGeo.Gnomonic
open Set DiskMoment Spherical
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {o : Center} (F : Gnomonic o)

def down (p : Center) : Plane :=
  (⟪F.e,p.val⟫ / ⟪o.val,p.val⟫,⟪F.f,p.val⟫ / ⟪o.val,p.val⟫)

theorem down_measurable : Measurable F.down := by
  have cont (x : Point) : Continuous (fun p : Center => ⟪x,p.val⟫) :=
    continuous_const.inner continuous_subtype_val
  exact ((cont F.e).measurable.div (cont o.val).measurable).prodMk
    ((cont F.f).measurable.div (cont o.val).measurable)

theorem down_sky (x : Plane) : F.down (F.sky x) = x := by
  have nz := (inv_pos.mpr (F.affine_pos x)).ne'
  have ef : ⟪F.e,F.f⟫ = 0 := (real_inner_comm _ _).trans F.basis.yx
  rw [down,F.sky_height]
  change (⟪F.e,‖F.affine x‖⁻¹ • F.affine x⟫ / _,⟪F.f,‖F.affine x‖⁻¹ • F.affine x⟫ / _) = x
  rw [real_inner_smul_right,real_inner_smul_right,mul_div_cancel_left₀ _ nz,
    mul_div_cancel_left₀ _ nz]
  simp only [affine,lift_apply,inner_add_right,real_inner_smul_right,
    F.basis.xp,F.basis.yp,F.basis.xx,F.basis.yy,F.basis.yx,ef,
    mul_zero,mul_one,add_zero,zero_add]

theorem decomposition (p : Point) :
    p = ⟪o.val,p⟫ • o.val + (⟪F.e,p⟫ • F.e + ⟪F.f,p⟫ • F.f) := by
  have li := independent F.basis
  have full := li.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,finrank_euclideanSpace_fin])
  have mem : p ∈ Submodule.span ℝ (Set.range ![o.val,F.e,F.f]) := by rw [full]; trivial
  obtain ⟨a,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  rw [Fin.sum_univ_three] at h
  change a 0 • o.val + a 1 • F.e + a 2 • F.f = p at h
  have pp : ⟪o.val,o.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,o.property,one_pow]
  have pe : ⟪o.val,F.e⟫ = 0 := (real_inner_comm _ _).trans F.basis.xp
  have pf : ⟪o.val,F.f⟫ = 0 := (real_inner_comm _ _).trans F.basis.yp
  have ef : ⟪F.e,F.f⟫ = 0 := (real_inner_comm _ _).trans F.basis.yx
  rw [← h]
  simp only [inner_add_right,real_inner_smul_right,pp,pe,pf,ef,F.basis.xp,F.basis.yp,
    F.basis.xx,F.basis.yy,F.basis.yx,mul_zero,mul_one,add_zero,zero_add,add_assoc]

theorem affine_down {p : Center} (pos : 0 < ⟪o.val,p.val⟫) :
    F.affine (F.down p) = ⟪o.val,p.val⟫⁻¹ • p.val := by
  rw [affine,lift_apply,down]
  conv_rhs => rhs; rw [F.decomposition p.val]
  simp only [smul_add,smul_smul,inv_mul_cancel₀ pos.ne',one_smul,div_eq_inv_mul]

theorem sky_down {p : Center} (pos : 0 < ⟪o.val,p.val⟫) : F.sky (F.down p) = p := by
  apply Subtype.ext
  change normalizeRay (F.affine (F.down p)) = p.val
  rw [normalizeRay,F.affine_down pos,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
    p.property,mul_one,inv_inv,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]

theorem cap_inverse {R : ℝ} (hr : 0 < R) (top : R ≤ 1)
    {p : Center} (hp : p ∈ Metric.closedBall o (R/2)) :
    F.sky (F.down p) = p ∧ F.down p ∈ Green.interior R := by
  have d : dist o.val p.val ≤ R/2 := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hp
  have a := pow_le_pow_left₀ dist_nonneg d 2
  rw [CapLip.dist_sq] at a
  have above : 1/2 < ⟪o.val,p.val⟫ := by
    linarith only [a,pow_le_pow_left₀ hr.le top 2]
  have pos : 0 < ⟪o.val,p.val⟫ := by linarith only [above]
  refine ⟨F.sky_down pos,?_⟩
  change DiskMoment.sq (F.down p) < R^2
  have eq := F.affine_sq (F.down p)
  rw [F.affine_down pos,norm_smul,p.property,mul_one,
    Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_pow] at eq
  have low : (1/2:ℝ)^2 < ⟪o.val,p.val⟫^2 :=
    pow_lt_pow_left₀ above (by norm_num) (by decide)
  rw [← sub_eq_of_eq_add' eq]
  apply (sub_lt_iff_lt_add).mpr
  rw [inv_eq_one_div,div_lt_iff₀ (by positivity)]
  linarith only [a,sq_nonneg (⟪o.val,p.val⟫-1),mul_lt_mul_of_pos_right low (pow_pos hr 2)]

end Thomson.DyadicGeo.Gnomonic
