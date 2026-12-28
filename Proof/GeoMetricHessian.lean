module

public import GeoAlignedKernel
public import GeoMetricCovariant

@[expose] public section

/-!
# A local metric bound controls the entire tangent Hessian

A cyclic combination of metric derivatives recovers the Hessian paired
with each image column. Near orthonormality prevents collapse, so those
two pairings suffice. This argument makes no choice of an orientation.
-/
noncomputable section
namespace Thomson.DyadicGeo
open DiskMoment SourceKernel
open scoped RealInnerProductSpace

variable {Y : Development} {p : Center} {r B : ℝ} {u v w x y : Point}

theorem MapGerm.koszul (g : MapGerm Y p.val) (u v w : Point) :
    2 * dot (vec (fderiv ℝ (fderiv ℝ Y) p.val w u)) (vec (fderiv ℝ Y p.val v)) =
      change Y p.val u v w + change Y p.val w v u - change Y p.val u w v := by
  have sym := g.smooth.isSymmSndFDerivAt (by simp)
  unfold change
  rw [sym u w,sym v w,sym v u]
  unfold dot
  ring

theorem LocalMetric.change_bound (m : LocalMetric Y p r B) (hr : 0 ≤ r)
    (hu : ⟪p.val,u⟫ = 0) (hv : ⟪p.val,v⟫ = 0) (hw : ⟪p.val,w⟫ = 0)
    (nu : ‖u‖ ≤ 1) (nv : ‖v‖ ≤ 1) (nw : ‖w‖ ≤ 1) :
    |r * change Y p.val u v w| ≤ B := by
  rw [abs_mul,abs_of_nonneg hr]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (m.2 u v w hu hv hw nu nv nw)
  
theorem LocalMetric.hessian_pair (m : LocalMetric Y p r B) (hr : 0 ≤ r)
    (hw : ⟪p.val,w⟫ = 0) (hu : ⟪p.val,u⟫ = 0) (hv : ⟪p.val,v⟫ = 0)
    (nw : ‖w‖ ≤ 1) (nu : ‖u‖ ≤ 1) (nv : ‖v‖ ≤ 1) :
    |r * dot (vec (fderiv ℝ (fderiv ℝ Y) p.val w u)) (vec (fderiv ℝ Y p.val v))| ≤ 3/2*B := by
  have a := abs_le.mp (m.change_bound hr hu hv hw nu nv nw)
  have b := abs_le.mp (m.change_bound hr hw hv hu nw nv nu)
  have c := abs_le.mp (m.change_bound hr hu hw hv nu nw nv)
  have h := congrArg (fun t => r*t) (m.1.koszul u v w)
  rw [abs_le]
  constructor <;> linarith only [h,a,b,c]

private theorem gram_pair {a b : Plane} (small : B ≤ 1/4)
    (aa : |DiskMoment.sq a - 1| ≤ B) (bb : |DiskMoment.sq b - 1| ≤ B)
    (ab : |dot a b| ≤ B) :
    1/2 ≤ det a b ^ 2 ∧ DiskMoment.sq a ≤ 2 ∧ DiskMoment.sq b ≤ 2 := by
  have id : det a b ^ 2 + dot a b ^ 2 = DiskMoment.sq a * DiskMoment.sq b := by
    unfold det dot DiskMoment.sq
    ring
  have x := abs_le.mp aa
  have y := abs_le.mp bb
  have k := pow_le_pow_left₀ (abs_nonneg _) (ab.trans small) 2
  rw [sq_abs] at k
  have l : 3/4 ≤ DiskMoment.sq a := by linarith only [x,small]
  have t : 3/4 ≤ DiskMoment.sq b := by linarith only [y,small]
  refine ⟨?_,by linarith only [x,small],by linarith only [y,small]⟩
  linarith only [id,k,mul_le_mul l t (by norm_num) (by linarith only [l])]

private theorem norm_pair {a b : Plane} (z : ℂ) (nn : 0 ≤ B)
    (gram : 1/2 ≤ det a b ^ 2 ∧ DiskMoment.sq a ≤ 2 ∧ DiskMoment.sq b ≤ 2)
    (u : |r * dot (vec z) a| ≤ 3/2*B) (v : |r * dot (vec z) b| ≤ 3/2*B) :
    r*‖z‖ ≤ 6*B := by
  have cost : det a b ^ 2 * (r*‖z‖)^2 ≤
      2*DiskMoment.sq b * (r * dot (vec z) a)^2 +
      2*DiskMoment.sq a * (r * dot (vec z) b)^2 := by
    let A := r * dot (vec z) a
    let D := r * dot (vec z) b
    have e : det a b ^ 2 * (r*‖z‖)^2 +
        (A*b.1+D*a.1)^2 + (A*b.2+D*a.2)^2 =
        2*DiskMoment.sq b*A^2 + 2*DiskMoment.sq a*D^2 := by
      rw [mul_pow,sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re z)]
      unfold A D dot vec DiskMoment.sq det
      simp only
      ring
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq e)
  have mult (x : Plane) (h : DiskMoment.sq x ≤ 2) (t : ℝ) (ht : |t| ≤ 3/2*B) :
      2*DiskMoment.sq x*t^2 ≤ 4*(3/2*B)^2 := by
    have q := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at q
    exact mul_le_mul (by linarith only [h]) q (sq_nonneg _) (by norm_num)
  have sq : (r*‖z‖)^2 ≤ (6*B)^2 := by
    linarith only [mul_le_mul_of_nonneg_right gram.1 (sq_nonneg (r*‖z‖)),cost,
      mult b gram.2.2 _ u,mult a gram.2.1 _ v]
  exact (le_abs_self _).trans ((sq_le_sq.mp sq).trans_eq (abs_of_nonneg (by positivity)))

theorem LocalMetric.gram (m : LocalMetric Y p r B) (hr : 0 ≤ r) (small : B ≤ 1/4)
    (frame : TangentBasis p x y) :
    let a := vec (fderiv ℝ Y p.val x)
    let b := vec (fderiv ℝ Y p.val y)
    1/2 ≤ det a b ^ 2 ∧ DiskMoment.sq a ≤ 2 ∧ DiskMoment.sq b ≤ 2 := by
  have u : ⟪p.val,x⟫ = 0 := (real_inner_comm _ _).trans frame.xp
  have v : ⟪p.val,y⟫ = 0 := (real_inner_comm _ _).trans frame.yp
  have nx : ‖x‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [← real_inner_self_eq_norm_sq,frame.xx,one_pow])
  have ny : ‖y‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [← real_inner_self_eq_norm_sq,frame.yy,one_pow])
  have h (a b : Point) (ha : ⟪p.val,a⟫ = 0) (hb : ⟪p.val,b⟫ = 0)
      (na : ‖a‖ ≤ 1) (nb : ‖b‖ ≤ 1) : |coeff Y p.val a b - ⟪a,b⟫| ≤ B :=
    (le_add_of_nonneg_right (mul_nonneg hr (abs_nonneg _))).trans (m.2 a b x ha hb u na nb nx)
  have xx := h x x u u nx nx
  have yy := h y y v v ny ny
  have xy := h x y u v nx ny
  rw [frame.xx] at xx
  rw [frame.yy] at yy
  rw [real_inner_comm,frame.yx,sub_zero] at xy
  apply gram_pair small
  · simpa only [coeff,dot,DiskMoment.sq,pow_two] using xx
  · simpa only [coeff,dot,DiskMoment.sq,pow_two] using yy
  exact xy

theorem LocalMetric.hessian_bound (m : LocalMetric Y p r B) (hr : 0 ≤ r) (small : B ≤ 1/4)
    (hw : ⟪p.val,w⟫ = 0) (hu : ⟪p.val,u⟫ = 0) (nw : ‖w‖ ≤ 1) (nu : ‖u‖ ≤ 1) :
    r * ‖fderiv ℝ (fderiv ℝ Y) p.val w u‖ ≤ 6*B := by
  obtain ⟨F⟩ := Gnomonic.exists_frame p
  have nn := (abs_nonneg _).trans (m.change_bound hr hw hw hw nw nw nw)
  apply norm_pair _ nn (m.gram hr small F.basis)
  · apply m.hessian_pair hr hw hu ((real_inner_comm _ _).trans F.basis.xp) nw nu
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,F.basis.xx,one_pow]
  · apply m.hessian_pair hr hw hu ((real_inner_comm _ _).trans F.basis.yp) nw nu
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,F.basis.yy,one_pow]

end Thomson.DyadicGeo
