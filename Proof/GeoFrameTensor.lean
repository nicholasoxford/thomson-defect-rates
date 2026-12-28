module

public import GeoFrameGram
public import GeoPolarBounds

@[expose] public section

/-!
# The ambient polar formula equals the two dimensional stretch tensor

A positive oriented area fixes the sign of the determinant square root.
The other square root is the norm of the nonvanishing linear part.
-/
noncomputable section
namespace Thomson.DyadicGeo.Frame
open Real

private theorem polar_algebra (f : Axes) (a b c : ℝ) (pos : 0 < a+c) (i k : Fin 3) :
    let g := f.eval 1 0 1 i k
    let tr := (b^2+c^2) + (a^2+b^2)
    let D := a*c-b^2
    let H := f.eval (b^2+c^2) (-((a+c)*b)) (a^2+b^2) i k
    (tr*g-H+D*g) / √(tr + 2*D) - g = f.eval (a-1) b (c-1) i k := by
  dsimp only
  rw [show b^2+c^2+(a^2+b^2)+2*(a*c-b^2) = (a+c)^2 by ring,sqrt_sq pos.le]
  rw [sub_eq_iff_eq_add,div_eq_iff pos.ne']
  simp only [Axes.eval,Axes.form]
  ring

private theorem polar_value (j : PolarJet) (f : Axes) (ab : Fin 3 × Fin 3) :
    let g := f.eval 1 0 1 ab.1 ab.2
    let tr := ‖j.b‖^2 + ‖j.a‖^2
    let D := (star j.a*j.b).im
    let H := f.eval (‖j.b‖^2) (-(star j.a*j.b).re) (‖j.a‖^2) ab.1 ab.2
    (tr*g-H+D*g) / √(tr + 2*D) - g = j.tensor f ab := by
  let a := (star j.U*j.a).re
  let b := j.s12
  let c := (star j.U*j.b).im
  have pos : 0 < a+c := j.diagonal_sum.symm ▸ norm_pos_iff.mpr (linearPart_ne j.pos)
  have aa : ‖j.a‖^2 = a^2 + b^2 := (j.coframe_sq j.a).symm
  have cc : ‖j.b‖^2 = b^2 + c^2 := by
    have e := (j.coframe_sq j.b).symm
    rw [j.re_b] at e
    exact e
  have re : (star j.a*j.b).re = (a+c)*b := by
    rw [← j.coframe_product,congrFun Complex.star_def (star j.U*j.a),Complex.mul_re,
      Complex.conj_re,Complex.conj_im,j.re_b]
    unfold a b c PolarJet.s12
    ring
  have im : (star j.a*j.b).im = a*c-b^2 := by
    rw [← j.coframe_product,congrFun Complex.star_def (star j.U*j.a),Complex.mul_im,
      Complex.conj_re,Complex.conj_im,j.re_b]
    unfold a b c PolarJet.s12
    ring
  dsimp only
  rw [aa,cc,re,im]
  exact polar_algebra f a b c pos ab.1 ab.2

theorem raw_tensor {p : Center} {x y : Point} {Y : Development}
    (h : TangentBasis p x y) (hy : MapGerm Y p.val) (o : orientation Y p.val x y)
    (sign : ℝ) (ab : Fin 3 × Fin 3) :
    raw Y ab p.val = (hy.jet o).tensor (h.axes sign) ab := by
  rw [raw,trace_eq h hy o,det_eq h hy o,sqrt_sq (hy.jet o).pos.le,
    metric_eq h sign,gram_eq h hy o sign]
  exact polar_value _ _ _

end Thomson.DyadicGeo.Frame
