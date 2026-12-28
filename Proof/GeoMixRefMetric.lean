module

public import GeoMixRefFactor
public import GeoKernelBase

@[expose] public section

/-! # The contribution of the reference jets to the metric and its variation -/
noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open SourceKernel
open scoped RealInnerProductSpace

private theorem small_factor {a b c L : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ L) (hc : |c| ≤ 1) : |a*b*c| ≤ L := by
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc).trans
    ((mul_le_of_le_one_left (abs_nonneg _) ha).trans hb)

theorem metric_from_jet {p : Center} {Z : Point →L[ℝ] ℂ}
    {Y : Development} {a r C : ℝ} {b : Point → ℝ}
    (hr : 0 < r) (nn : 0 ≤ a) (up : a ≤ 1) (e : |a^2 - 1| ≤ r^2)
    (bd : ∀ x : Point, ⟪p.val,x⟫ = 0 → ‖x‖ ≤ 1 → |b x| ≤ C*r)
    (u v w : Point) (hu : ⟪p.val,u⟫ = 0) (hv : ⟪p.val,v⟫ = 0) (hw : ⟪p.val,w⟫ = 0)
    (nu : ‖u‖ ≤ 1) (nv : ‖v‖ ≤ 1) (nw : ‖w‖ ≤ 1)
    (base : ∀ x y : Point, ⟪p.val,x⟫ = 0 → DiskMoment.dot (vec (Z x)) (vec (Z y)) = ⟪x,y⟫)
    (jet : ∀ x : Point, ⟪p.val,x⟫ = 0 →
      fderiv ℝ Y p.val x = a • Z x ∧
      fderiv ℝ (fderiv ℝ Y) p.val w x = b w • Z x + b x • Z w) :
    |coeff Y p.val u v - ⟪u,v⟫| + r * |change Y p.val u v w| ≤ (1 + 4*C) * r^2 := by
  obtain ⟨du,eu⟩ := jet u hu
  obtain ⟨dv,ev⟩ := jet v hv
  have small (x y : Point) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) :
      |⟪x,y⟫| ≤ 1 := (abs_real_inner_le_norm x y).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ny).trans nx)
  have value : coeff Y p.val u v = a^2 * ⟪u,v⟫ := by
    rw [coeff,du,dv,← base u v hu]
    simp only [vec,DiskMoment.dot,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have vary : change Y p.val u v w =
      (a * b w * ⟪u,v⟫ + a * b u * ⟪w,v⟫) +
      (a * b w * ⟪u,v⟫ + a * b v * ⟪u,w⟫) := by
    rw [change,du,dv,eu,ev,← base u v hu,← base w v hw,← base u w hu]
    simp only [vec,DiskMoment.dot,Complex.smul_re,Complex.smul_im,smul_eq_mul,
      Complex.add_re,Complex.add_im]
    ring
  have top : |a| ≤ 1 := (abs_of_nonneg nn).trans_le up
  have h₁ := small_factor top (bd w hw nw) (small u v nu nv)
  have h₂ := small_factor top (bd u hu nu) (small w v nw nv)
  have h₃ := small_factor top (bd v hv nv) (small u w nu nw)
  have error₁ : |coeff Y p.val u v - ⟪u,v⟫| ≤ r^2 := by
    rw [value,← sub_one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (small u v nu nv)).trans e
  have error₂ : |change Y p.val u v w| ≤ (C*r+C*r)+(C*r+C*r) := by
    rw [vary]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h₁ h₂))
      ((abs_add_le _ _).trans (add_le_add h₁ h₃)))
  exact (add_le_add error₁ (mul_le_mul_of_nonneg_left error₂ hr.le)).trans_eq (by ring)

end Thomson.DyadicGeo.ShellMix
