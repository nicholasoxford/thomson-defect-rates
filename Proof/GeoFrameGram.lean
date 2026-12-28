module

public import GeoFrameAxes
public import GeoFrameRaw
public import GeoSpinRecover

@[expose] public section

/-! # Entries and characteristic coefficients in an arbitrary tangent frame -/
noncomputable section
namespace Thomson.DyadicGeo.Frame
open SourceKernel Real
open scoped RealInnerProductSpace

variable {p : Center} {x y : Point} {Y : Development}

theorem metric_eq (h : TangentBasis p x y) (sign : ℝ) (a b : Fin 3) :
    metric p.val a b = (h.axes sign).eval 1 0 1 a b := by
  have xy : ⟪x,y⟫ = 0 := (real_inner_comm _ _).trans h.yx
  rw [metric,h.generator_eq sign a,h.generator_eq sign b]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    h.xx,h.yy,h.yx,xy,Axes.eval,Axes.form]
  ring

private theorem dot_combo (a b : ℂ) (u v s t : ℝ) :
    DiskMoment.dot (vec (v • a - u • b)) (vec (t • a - s • b)) =
      Axes.form (‖b‖^2) (-(star a*b).re) (‖a‖^2) u v s t := by
  rw [sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re a),
    sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re b)]
  simp only [DiskMoment.dot,vec,Complex.sub_re,Complex.sub_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,Axes.form,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem gram_eq (h : TangentBasis p x y) (hy : MapGerm Y p.val) (o : orientation Y p.val x y)
    (sign : ℝ) (a b : Fin 3) :
    let j := hy.jet o
    gram Y p.val a b = (h.axes sign).eval (‖j.b‖^2) (-(star j.a*j.b).re) (‖j.a‖^2) a b := by
  rw [gram,coeff,h.generator_eq sign a,h.generator_eq sign b,map_sub,map_sub,
    map_smul,map_smul,map_smul,map_smul]
  exact dot_combo _ _ _ _ _ _

theorem trace_eq (h : TangentBasis p x y) (hy : MapGerm Y p.val) (o : orientation Y p.val x y) :
    trace Y p.val = ‖(hy.jet o).b‖^2 + ‖(hy.jet o).a‖^2 := by
  simp only [trace,gram_eq h hy o 1]
  exact (h.axes 1).trace _ _ _

theorem det_eq (h : TangentBasis p x y) (hy : MapGerm Y p.val) (o : orientation Y p.val x y) :
    det Y p.val = (star (hy.jet o).a * (hy.jet o).b).im ^ 2 := by
  let j := hy.jet o
  have eq := Complex.sq_norm_sub_sq_re (star j.a*j.b)
  rw [norm_mul,norm_star,mul_pow] at eq
  simp only [det,trace_eq h hy o,gram_eq h hy o 1]
  rw [(h.axes 1).trace_sq]
  change ( (‖j.b‖^2 + ‖j.a‖^2)^2 -
    ((‖j.b‖^2)^2 + 2*(-(star j.a*j.b).re)^2 + (‖j.a‖^2)^2) ) / 2 =
      (star j.a*j.b).im^2
  linarith only [eq]

theorem det_pos (h : TangentBasis p x y) (hy : MapGerm Y p.val) (o : orientation Y p.val x y) :
    0 < det Y p.val := by
  rw [det_eq h hy o]
  exact sq_pos_of_pos (hy.jet o).pos

theorem trace_pos (h : TangentBasis p x y) (hy : MapGerm Y p.val) (o : orientation Y p.val x y) :
    0 < trace Y p.val := by
  have nz : (hy.jet o).a ≠ 0 := by
    intro zero
    have a := (hy.jet o).pos
    rw [zero,star_zero,zero_mul,Complex.zero_im] at a
    exact lt_irrefl _ a
  rw [trace_eq h hy o]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr nz))

theorem denom_pos (h : TangentBasis p x y) (hy : MapGerm Y p.val) (o : orientation Y p.val x y) :
    0 < trace Y p.val + 2 * √(det Y p.val) :=
  add_pos_of_pos_of_nonneg (trace_pos h hy o) (by positivity)

end Thomson.DyadicGeo.Frame
