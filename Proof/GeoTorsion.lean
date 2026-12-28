module

public import GeoDevelop

@[expose] public section

/-!
# Polar decomposition of an oriented coframe

Equality of the mixed covariant derivatives fixes the curl of the
symmetric part in terms of the rotation angles. On a latitude the
moving frame contributes an additional term to the phase derivative.
-/
noncomputable section
namespace Thomson.DyadicGeo

structure PolarJet where
  a : ℂ
  b : ℂ
  ax : ℂ
  ay : ℂ
  bx : ℂ
  byy : ℂ
  pos : 0 < (star a * b).im
  torsion : bx = ay

namespace PolarJet
variable (j : PolarJet)

def U := polarUnit (linearPart j.a j.b)
def xangle := (linearPart j.ax j.bx / linearPart j.a j.b).im
def yangle := (linearPart j.ay j.byy / linearPart j.a j.b).im

def s11 := (star j.U * j.a).re - 1
def s12 := (star j.U * j.a).im
def s22 := (star j.U * j.b).im - 1

def ax' := star j.U * (j.ax - Complex.I * (j.xangle : ℂ) * j.a)
def ay' := star j.U * (j.ay - Complex.I * (j.yangle : ℂ) * j.a)
def bx' := star j.U * (j.bx - Complex.I * (j.xangle : ℂ) * j.b)
def byy' := star j.U * (j.byy - Complex.I * (j.yangle : ℂ) * j.b)

theorem U_norm : ‖j.U‖ = 1 := polarUnit_norm (linearPart_ne j.pos)

theorem re_b : (star j.U * j.b).re = j.s12 := by
  have h : (star j.U * linearPart j.a j.b).im = 0 := by
    rw [U,polarUnit,Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div₀,
      Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_im]
  rw [linearPart,mul_sub,mul_left_comm _ Complex.I,Complex.sub_im,Complex.I_mul_im] at h
  exact (sub_eq_zero.mp h).symm

theorem curl : j.bx' - j.ay' =
    Complex.I * ((j.yangle : ℂ) * (star j.U * j.a) - (j.xangle : ℂ) * (star j.U * j.b)) := by
  rw [bx',ay',j.torsion]
  ring

theorem curl_re : j.bx'.re - j.ay'.re = (1+j.s22)*j.xangle - j.s12*j.yangle := by
  rw [← Complex.sub_re,j.curl,Complex.I_mul_re,Complex.sub_im,Complex.im_ofReal_mul,
    Complex.im_ofReal_mul,s12,s22]
  ring

theorem curl_im : j.bx'.im - j.ay'.im = (1+j.s11)*j.yangle - j.s12*j.xangle := by
  rw [← Complex.sub_im,j.curl,Complex.I_mul_im,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,j.re_b,s11]
  ring

theorem dphase (s c : ℝ) :
    (((s:ℂ)*j.ay + (c:ℂ)*j.b - Complex.I*((s:ℂ)*j.byy - (c:ℂ)*j.a)) /
      (j.a - Complex.I*j.b)).im = s*j.yangle + c := by
  have rot : Complex.I * linearPart j.a j.b = Complex.I * j.a + j.b := by
    rw [linearPart,mul_sub,← mul_assoc,Complex.I_mul_I,neg_one_mul,sub_neg_eq_add]
  have eq : (s:ℂ)*j.ay + (c:ℂ)*j.b - Complex.I*((s:ℂ)*j.byy - (c:ℂ)*j.a) =
      (s:ℂ) * linearPart j.ay j.byy + (c:ℂ)*Complex.I*linearPart j.a j.b := by
    rw [mul_assoc (c:ℂ) Complex.I,rot,linearPart]
    ring
  rw [eq,← linearPart,add_div,mul_div_assoc,mul_div_cancel_right₀ _ (linearPart_ne j.pos),
    Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul,Complex.I_im,mul_one]
  rfl

end PolarJet
end Thomson.DyadicGeo
