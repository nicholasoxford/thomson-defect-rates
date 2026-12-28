module

public import GeoKernelTransfer

@[expose] public section

/-! # Reference derivatives and the local cost of spherical smoothing -/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open MeasureTheory Filter Topology Spherical RoundCenter DiskMoment.Green
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {r : ℝ} {p : Center} {u v w : Point} {s : Set Center}
    {Z : Point →L[ℝ] ℂ}

theorem reference_jet (hr : 0 < r) (rs : r ≤ 1)
    (zero : Z p.val = 0) (hv : ⟪p.val,v⟫ = 0) (hw : ⟪p.val,w⟫ = 0) :
    fderiv ℝ (smoothed Z r) p.val v = (1-r^2/16) • Z v ∧
    fderiv ℝ (fderiv ℝ (smoothed Z r)) p.val w v = 0 := by
  let L : Point →L[ℝ] ℂ := (1-r^2/16) • Z
  have eq : smoothed Z r =ᶠ[𝓝 p.val] (L ∘ normalizeRay) := by
    have h : 0 < ‖p.val‖ := by rw [p.property]; exact zero_lt_one
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with x hx
    exact reference hr (rs.trans (by norm_num)) Z ⟨_, normalizeRay_unit hx⟩
  have sl : ContDiff ℝ 2 L := L.contDiff
  have dl : fderiv ℝ L = fun _ => L := funext (fun _ => L.hasFDerivAt.fderiv)
  rw [eq.fderiv_eq,(eq.fderiv (𝕜 := ℝ)).fderiv_eq,radial_first sl p.property hv,
    radial_second sl p.property hv hw,dl]
  simp [L,zero]


theorem reference_error (hr : 0 < r) (rs : r ≤ 1)
    (zero : Z p.val = 0) (hu : ⟪p.val,u⟫ = 0) (hv : ⟪p.val,v⟫ = 0)
    (hw : ⟪p.val,w⟫ = 0) (nu : ‖u‖ ≤ 1) (nv : ‖v‖ ≤ 1)
    (base : DiskMoment.dot (vec (Z u)) (vec (Z v)) = ⟪u,v⟫) :
    |coeff (smoothed Z r) p.val u v - ⟪u,v⟫| +
      r * |change (smoothed Z r) p.val u v w| ≤ 1 * r^2 := by
  obtain ⟨du,eu⟩ := reference_jet hr rs zero hu hw
  obtain ⟨dv,ev⟩ := reference_jet hr rs zero hv hw
  have val : coeff (smoothed Z r) p.val u v = (1-r^2/16)^2 * ⟪u,v⟫ := by
    rw [coeff,du,dv,←base]
    simp only [vec,DiskMoment.dot,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have van : change (smoothed Z r) p.val u v w = 0 := by
    rw [change,eu,ev]
    simp [vec,DiskMoment.dot]
  rw [val,van,abs_zero,mul_zero,add_zero,one_mul,←sub_one_mul,abs_mul]
  have cv : |⟪u,v⟫| ≤ 1 := (abs_real_inner_le_norm u v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) nv).trans nu)
  refine (mul_le_of_le_one_right (abs_nonneg _) cv).trans ?_
  have t : 0 ≤ 1-r^2/16 := by linarith only [pow_le_pow_left₀ hr.le rs 2]
  have one : (1-r^2/16)^2 ≤ 1 := pow_le_one₀ t (by linarith only [sq_nonneg r])
  rw [abs_of_nonpos (sub_nonpos.mpr one)]
  linarith only [sq_nonneg r,sq_nonneg (r^2)]

end Thomson.DyadicGeo.SourceKernel

