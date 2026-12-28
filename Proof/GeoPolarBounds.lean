module

public import GeoMetricHessian

@[expose] public section

/-!
# Quantitative polar stretch and rotation bounds on a tangent frame

All estimates follow from LocalMetric. Positivity of the oriented
Jacobian chooses the positive square root. No independent Hessian or
angular-velocity bound is assumed.
-/
noncomputable section
namespace Thomson.DyadicGeo
open DiskMoment SourceKernel
open scoped RealInnerProductSpace

namespace PolarJet
variable (j : PolarJet)

theorem diagonal_sum : (star j.U*j.a).re + (star j.U*j.b).im = ‖linearPart j.a j.b‖ := by
  let z := linearPart j.a j.b
  have nz : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (linearPart_ne j.pos))
  have e : star j.U * linearPart j.a j.b = (‖z‖:ℂ) := by
    change star (z / (‖z‖:ℂ)) * z = _
    rw [Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div₀,Complex.conj_mul',
      div_eq_iff nz]
    ring
  have a := congrArg Complex.re e
  rw [linearPart,mul_sub,mul_left_comm _ Complex.I,Complex.sub_re,Complex.I_mul_re,
    sub_neg_eq_add,Complex.ofReal_re] at a
  exact a

theorem coframe_product :
    star (star j.U*j.a) * (star j.U*j.b) = star j.a*j.b := by
  have unit : j.U * star j.U = 1 := by
    rw [mul_comm,Complex.star_def,Complex.conj_mul',j.U_norm,Complex.ofReal_one,one_pow]
  rw [star_mul,star_star,mul_assoc,← mul_assoc j.U,unit,one_mul]

theorem coframe_sq (a : ℂ) :
    (star j.U*a).re ^ 2 + (star j.U*a).im ^ 2 = ‖a‖^2 := by
  rw [add_comm,← sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re _),norm_mul,
    norm_star,j.U_norm,one_mul]

structure Small (B : ℝ) : Prop where
  aa : |‖j.a‖^2 - 1| ≤ B
  bb : |‖j.b‖^2 - 1| ≤ B
  ab : |(star j.a*j.b).re| ≤ B
  small : B ≤ 1/4

variable {j : PolarJet} {B r : ℝ}

theorem Small.trace (h : j.Small B) : 1 ≤ ‖linearPart j.a j.b‖ := by
  have det := j.pos
  rw [← j.coframe_product,congrFun Complex.star_def (star j.U*j.a),Complex.mul_im,Complex.conj_re,Complex.conj_im,
    j.re_b] at det
  have a := j.coframe_sq j.a
  have b := j.coframe_sq j.b
  rw [j.re_b] at b
  change (star j.U*j.a).re^2 + j.s12^2 = ‖j.a‖^2 at a
  change 0 < (star j.U*j.a).re * (star j.U*j.b).im + -j.s12 * j.s12 at det
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [← j.diagonal_sum]
  linarith only [a,b,det,(abs_le.mp h.aa).1,(abs_le.mp h.bb).1,h.small]

theorem Small.off (h : j.Small B) : |j.s12| ≤ B := by
  have a := h.ab
  rw [← j.coframe_product,congrFun Complex.star_def (star j.U*j.a),Complex.mul_re,Complex.conj_re,Complex.conj_im,
    j.re_b] at a
  have e : (star j.U*j.a).re * j.s12 - -(star j.U*j.a).im * (star j.U*j.b).im =
      j.s12 * ‖linearPart j.a j.b‖ := by
    rw [← j.diagonal_sum,s12]
    ring
  rw [e,abs_mul,abs_of_nonneg (norm_nonneg _)] at a
  exact (le_mul_of_one_le_right (abs_nonneg _) h.trace).trans a

private theorem diagonal_error {x y q : ℝ} (pos : 0 < x) (near : |q-1| ≤ B)
    (sq : x^2+y^2 = q) (off : |y| ≤ B) (top : B ≤ 1/4) : |x-1| ≤ 2*B := by
  have m : y^2 ≤ B := by
    rw [← sq_abs,pow_two]
    exact (mul_le_of_le_one_right (abs_nonneg _) (off.trans (by linarith only [top]))).trans off
  have b : |x^2-1| ≤ 2*B := by
    rw [abs_le] at near ⊢
    constructor <;> linarith only [near,sq,m,sq_nonneg y]
  rw [show x^2-1 = (x-1)*(x+1) by ring,abs_mul,abs_of_pos (by positivity : 0 < x+1)] at b
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [pos] : 1 ≤ x+1)).trans b

theorem Small.stretch (h : j.Small B) :
    |j.s11| ≤ 2*B ∧ |j.s12| ≤ B ∧ |j.s22| ≤ 2*B := by
  have det := j.pos
  rw [← j.coframe_product,congrFun Complex.star_def (star j.U*j.a),Complex.mul_im,Complex.conj_re,Complex.conj_im,
    j.re_b] at det
  have mul : 0 < (star j.U*j.a).re * (star j.U*j.b).im := by
    unfold s12 at det
    linarith only [det,sq_nonneg (star j.U*j.a).im]
  have pos := mul_pos_iff.mp mul
  have hs := h.trace
  rw [← j.diagonal_sum] at hs
  rcases pos with ⟨a,b⟩ | ⟨a,b⟩
  · have bb := j.coframe_sq j.b
    rw [j.re_b,add_comm] at bb
    exact ⟨diagonal_error a h.aa (j.coframe_sq j.a) h.off h.small,h.off,
      diagonal_error b h.bb bb h.off h.small⟩
  linarith only [a,b,hs]

structure Controlled (j : PolarJet) (r B : ℝ) : Prop where
  stretch : |j.s11| ≤ 2*B ∧ |j.s12| ≤ B ∧ |j.s22| ≤ 2*B
  angular : r*|j.xangle| ≤ 12*B ∧ r*|j.yangle| ≤ 12*B
  variation : r*‖j.ax'‖ ≤ 30*B ∧ r*‖j.bx'‖ ≤ 30*B ∧
    r*‖j.ay'‖ ≤ 30*B ∧ r*‖j.byy'‖ ≤ 30*B

theorem Small.controlled (h : j.Small B) (hr : 0 ≤ r)
    (ax : r*‖j.ax‖ ≤ 6*B) (bx : r*‖j.bx‖ ≤ 6*B)
    (ay : r*‖j.ay‖ ≤ 6*B) (byy : r*‖j.byy‖ ≤ 6*B) : j.Controlled r B := by
  have angle (a b : ℂ) (ha : r*‖a‖ ≤ 6*B) (hb : r*‖b‖ ≤ 6*B) :
      r * |(linearPart a b / linearPart j.a j.b).im| ≤ 12*B := by
    apply (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hr).trans
    rw [norm_div]
    apply (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) h.trace) hr).trans
    have e : ‖linearPart a b‖ ≤ ‖a‖+‖b‖ := by
      unfold linearPart
      exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,one_mul])
    linarith only [mul_le_mul_of_nonneg_left e hr,ha,hb]
  have first : r * |j.xangle| ≤ 12*B := angle _ _ ax bx
  have second : r * |j.yangle| ≤ 12*B := angle _ _ ay byy
  have var (a d : ℂ) (v : ℝ) (ha : |‖a‖^2-1| ≤ B)
      (hd : r*‖d‖ ≤ 6*B) (hv : r*|v| ≤ 12*B) :
      r*‖star j.U * (d - Complex.I * (v:ℂ) * a)‖ ≤ 30*B := by
    have bound : ‖a‖ ≤ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      linarith only [(abs_le.mp ha).2,h.small]
    rw [norm_mul,norm_star,j.U_norm,one_mul]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr).trans
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hd,hv,mul_le_mul_of_nonneg_left bound (mul_nonneg hr (abs_nonneg v))]
  exact ⟨h.stretch,⟨first,second⟩,var _ _ _ h.aa ax first,var _ _ _ h.bb bx first,
    var _ _ _ h.aa ay second,var _ _ _ h.bb byy second⟩

end PolarJet

variable {Y : Development} {p : Center} {r B : ℝ} {x y : Point}

theorem LocalMetric.polar_control (m : LocalMetric Y p r B) (hr : 0 ≤ r) (small : B ≤ 1/4)
    (frame : TangentBasis p x y) (pos : orientation Y p.val x y) :
    (m.1.jet pos).Controlled r B := by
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
  have norm (z : ℂ) : dot (vec z) (vec z) = ‖z‖^2 := by
    rw [sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re z)]
    simp only [vec,dot]
    ring
  have cross (a b : ℂ) : dot (vec a) (vec b) = (star a*b).re := by
    rw [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    simp only [vec,dot]
    ring
  rw [coeff,norm] at xx yy
  rw [coeff,cross] at xy
  have gram : (m.1.jet pos).Small B := ⟨xx,yy,xy,small⟩
  exact gram.controlled hr (m.hessian_bound hr small u u nx nx)
    (m.hessian_bound hr small u v nx ny) (m.hessian_bound hr small v u ny nx)
    (m.hessian_bound hr small v v ny ny)

end Thomson.DyadicGeo
