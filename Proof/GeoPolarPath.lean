module

public import GeoConnection
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# First variation of the polar stretch

The frame is parallel at the base point. Its velocity in the two frame
directions is (s,−t). Differentiating the unit phase gives the angular
correction on both co-rotated columns.
-/
noncomputable section
namespace Thomson.DyadicGeo.PolarJet
open Filter Topology

variable (j : PolarJet)

theorem symmetric_x : j.ax'.im = j.bx'.re := by
  let z := linearPart j.a j.b
  let w := linearPart j.ax j.bx
  have nz : z ≠ 0 := linearPart_ne j.pos
  have e : star j.U * z = (‖z‖:ℂ) := by
    change star (z / (‖z‖:ℂ)) * z = _
    rw [Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div₀,Complex.conj_mul',
      div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))]
    ring
  have a : j.ax' - Complex.I * j.bx' =
      (w / z - Complex.I * (j.xangle : ℂ)) * (star j.U * z) := by
    calc
      _ = star j.U * (w - Complex.I * (j.xangle : ℂ) * z) := by
        unfold ax' bx' w z linearPart
        ring
      _ = _ := by field_simp
  have h := congrArg Complex.im a
  rw [e,Complex.sub_im,Complex.I_mul_im,Complex.im_mul_ofReal,Complex.sub_im,
    Complex.I_mul_im,Complex.ofReal_re] at h
  change j.ax'.im - j.bx'.re = (j.xangle - j.xangle) * ‖z‖ at h
  exact sub_eq_zero.mp (h.trans (by ring))

def left (a b : ℂ) := star (polarUnit (linearPart a b)) * a
def right (a b : ℂ) := star (polarUnit (linearPart a b)) * b

variable {j} {a b : ℝ → ℂ} {s t : ℝ}

structure Path (j : PolarJet) (a b : ℝ → ℂ) (s t : ℝ) : Prop where
  a0 : a 0 = j.a
  b0 : b 0 = j.b
  da : HasDerivAt a ((s:ℂ)*j.ax - (t:ℂ)*j.ay) 0
  db : HasDerivAt b ((s:ℂ)*j.bx - (t:ℂ)*j.byy) 0

namespace Path
variable (h : Path j a b s t)

include h in
theorem positive : ∀ᶠ r in 𝓝 0, 0 < (star (a r) * b r).im := by
  have c : ContinuousAt (fun r => (star (a r) * b r).im) 0 :=
    Complex.continuous_im.continuousAt.comp (h.da.continuousAt.star.mul h.db.continuousAt)
  apply c.eventually
  exact lt_mem_nhds (by dsimp only; rw [h.a0,h.b0]; exact j.pos)

include h in
theorem phase : HasDerivAt (fun r => polarUnit (linearPart (a r) (b r)))
    (Complex.I * ((s*j.xangle-t*j.yangle : ℝ) : ℂ) * j.U) 0 := by
  have d : HasDerivAt (fun r => linearPart (a r) (b r))
      ((s:ℂ)*linearPart j.ax j.bx - (t:ℂ)*linearPart j.ay j.byy) 0 := by
    refine (h.da.sub (h.db.const_mul Complex.I)).congr_deriv ?_
    unfold linearPart
    ring
  refine (polarUnit_deriv d (by rw [h.a0,h.b0]; exact linearPart_ne j.pos)).congr_deriv ?_
  rw [h.a0,h.b0,sub_div,mul_div_assoc,mul_div_assoc,Complex.sub_im,
    Complex.im_ofReal_mul,Complex.im_ofReal_mul]
  rfl

include h in
theorem phaseStar : HasDerivAt (fun r => star (polarUnit (linearPart (a r) (b r))))
    (-Complex.I * ((s*j.xangle-t*j.yangle : ℝ) : ℂ) * star j.U) 0 := by
  apply h.phase.star.congr_deriv
  simp only [Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal]

include h in
theorem dleft : HasDerivAt (fun r => left (a r) (b r))
    ((s:ℂ)*j.ax' - (t:ℂ)*j.ay') 0 := by
  apply (h.phaseStar.mul h.da).congr_deriv
  rw [h.a0,h.b0,← U]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,ax',ay']
  ring

include h in
theorem dright : HasDerivAt (fun r => right (a r) (b r))
    ((s:ℂ)*j.bx' - (t:ℂ)*j.byy') 0 := by
  apply (h.phaseStar.mul h.db).congr_deriv
  rw [h.a0,h.b0,← U]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,bx',byy']
  ring

include h in
theorem ds11 : HasDerivAt (fun r => (left (a r) (b r)).re - 1)
    (s*j.ax'.re - t*j.ay'.re) 0 := by
  apply ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h.dleft).sub_const 1).congr_deriv
  change ((s:ℂ)*j.ax' - (t:ℂ)*j.ay').re = _
  rw [Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]

include h in
theorem ds12 : HasDerivAt (fun r => (left (a r) (b r)).im)
    (s*j.bx'.re - t*j.ay'.im) 0 := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h.dleft).congr_deriv
  change ((s:ℂ)*j.ax' - (t:ℂ)*j.ay').im = _
  rw [Complex.sub_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul,j.symmetric_x]

include h in
theorem ds22 : HasDerivAt (fun r => (right (a r) (b r)).im - 1)
    (s*j.bx'.im - t*j.byy'.im) 0 := by
  apply ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h.dright).sub_const 1).congr_deriv
  change ((s:ℂ)*j.bx' - (t:ℂ)*j.byy').im = _
  rw [Complex.sub_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]

end Path
end Thomson.DyadicGeo.PolarJet
