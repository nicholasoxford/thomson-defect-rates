module

public import ZonalDistinctDiff

@[expose] public section

/-!
# Coordinate rotations and differentiation of height functions
-/
noncomputable section
namespace Thomson.Spherical.Zonal
open MeasureTheory Real Set Legendre RoundCenter AnalyticEnergy
attribute [local instance] sphMeas sphBor

variable {a b : Fin 3}

def axis (a : Fin 3) : Point := EuclideanSpace.single a 1

theorem axis_l (i : Fin 3) (x : Point) : inner ℝ (axis i) x = x i := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem axis_r (i : Fin 3) (x : Point) : inner ℝ x (axis i) = x i := by
  rw [real_inner_comm,axis_l]

theorem axis_self (i : Fin 3) : axis i i = 1 := by simp [axis]
theorem axis_other (h : a ≠ b) : axis a b = 0 := by simp [axis,h.symm]

def rot (a b : Fin 3) (t : ℝ) : Point →ₗ[ℝ] Point where
  toFun x := x + ((cos t - 1)*x a - sin t*x b) • axis a +
     (sin t*x a + (cos t - 1)*x b) • axis b
  map_add' := by
    intro x y
    simp only [PiLp.add_apply,mul_add]
    module
  map_smul' := by
    intro c x
    simp only [RingHom.id_apply,PiLp.smul_apply,smul_eq_mul]
    module

theorem rot_inner (h : a ≠ b) (t : ℝ) (x y : Point) :
    inner ℝ (rot a b t x) (rot a b t y) = inner ℝ x y := by
  simp only [rot,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,axis_l,axis_r,axis_self,
    axis_other h,axis_other h.symm]
  linear_combination (x a*y a + x b*y b) * cos_sq_add_sin_sq t

def R (h : a ≠ b) (t : ℝ) : Point ≃ₗᵢ[ℝ] Point :=
  ((rot a b t).isometryOfInner (rot_inner h t)).toLinearIsometryEquiv rfl

theorem val_rot (h : a ≠ b) (t : ℝ) (x : Center) :
    (act (R h t) x).val = x.val +
      ((cos t - 1)*x.val a - sin t*x.val b) • axis a +
      (sin t*x.val a + (cos t - 1)*x.val b) • axis b := rfl

theorem act_zero (h : a ≠ b) (x : Center) : act (R h 0) x = x := by
  apply Subtype.ext
  simp [val_rot]

def A (a b : Fin 3) (p x : Center) : ℝ := p.val a*x.val a + p.val b*x.val b
def B (a b : Fin 3) (p x : Center) : ℝ := p.val b*x.val a - p.val a*x.val b

theorem coord_cont (a : Fin 3) : Continuous (fun x : Center => x.val a) := by
  simpa only [axis_l] using (show Continuous (fun x : Center => inner ℝ (axis a) x.val)
    from continuous_const.inner continuous_subtype_val)

theorem A_cont (a b : Fin 3) (p : Center) : Continuous (A a b p) :=
  (continuous_const.mul (coord_cont a)).add (continuous_const.mul (coord_cont b))

theorem B_cont (a b : Fin 3) (p : Center) : Continuous (B a b p) :=
  (continuous_const.mul (coord_cont a)).sub (continuous_const.mul (coord_cont b))

theorem rotate_height (h : a ≠ b) (p : Center) (t : ℝ) (x : Center) :
    height p (act (R h t) x) =
      height p x + (cos t - 1) * A a b p x + sin t * B a b p x := by
  simp only [height,val_rot,inner_add_right,real_inner_smul_right,axis_r,A,B]
  ring

theorem rotate_B (h : a ≠ b) (p : Center) (t : ℝ) (x : Center) :
    B a b p (act (R h t) x) = cos t*B a b p x - sin t*A a b p x := by
  simp only [B,A,val_rot,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    axis_self,axis_other h,axis_other h.symm]
  ring

theorem height_sep (h : a ≠ b) (p : Center) :
    Sep (fun t x => height p (act (R h t) x)) := by
  simp_rw [rotate_height]
  exact ((Sep.fixed _ (height_cont p)).add (Sep.term (fun t => cos t-1) _
    (Real.differentiableAt_cos.sub_const _) (A_cont _ _ _))).add
    (Sep.term sin _ Real.differentiableAt_sin (B_cont _ _ _))

theorem B_sep (h : a ≠ b) (p : Center) :
    Sep (fun t x => B a b p (act (R h t) x)) := by
  simp_rw [rotate_B]
  exact (Sep.term cos _ Real.differentiableAt_cos (B_cont _ _ _)).sub
    (Sep.term sin _ Real.differentiableAt_sin (A_cont _ _ _))

theorem height_deriv (h : a ≠ b) (p x : Center) :
    HasDerivAt (fun t => height p (act (R h t) x)) (B a b p x) 0 := by
  simp_rw [rotate_height]
  apply (((hasDerivAt_const _ _).add (((Real.hasDerivAt_cos _).sub_const _).mul_const _)).add
    ((Real.hasDerivAt_sin _).mul_const _)).congr_deriv
  simp

theorem B_deriv (h : a ≠ b) (p x : Center) :
    HasDerivAt (fun t => B a b p (act (R h t) x)) (- A a b p x) 0 := by
  simp_rw [rotate_B]
  apply (((Real.hasDerivAt_cos _).mul_const _).sub
    ((Real.hasDerivAt_sin _).mul_const _)).congr_deriv
  simp

theorem A_sum (p x : Center) : A 0 1 p x + A 1 2 p x + A 2 0 p x = 2*height p x := by
  simp only [A,height,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  ring

theorem B_sum (p x : Center) : B 0 1 p x ^2 + B 1 2 p x ^2 + B 2 0 p x ^2 =
    1-height p x^2 := by
  have e : inner ℝ p.val p.val * inner ℝ x.val x.val = 1 := by
    simp [p.property,x.property]
  simp only [B,height,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three] at e ⊢
  linear_combination e

end Thomson.Spherical.Zonal
