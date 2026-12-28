module

public import Coulomb
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Distortion for the differential of an equilateral face

A chord-plane velocity and its developed velocity have the same two
coefficients. Their squared lengths are compared using the three side
lengths. Testing the chord velocity against the spherical base point
controls the correction from radial projection. No unit normal to the
chord plane or lower bound on its enclosed area is needed.
-/
noncomputable section
namespace Thomson.DyadicGeo

private theorem mix_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) (b c : ℝ) :
    ‖b • u + c • w‖^2 = b^2*‖u‖^2 + c^2*‖w‖^2 +
      b*c*(‖u‖^2 + ‖w‖^2 - ‖u-w‖^2) := by
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,
    real_inner_smul_right,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  ring

variable {σ ε : ℝ}

theorem equilateral_norm {U V : ℂ} (hu : ‖U‖ = σ) (hv : ‖V‖ = σ)
    (hd : ‖V-U‖ = σ) (b c : ℝ) :
    ‖b • U + c • V‖^2 = σ^2*(b^2+b*c+c^2) := by
  rw [mix_norm,hu,hv,norm_sub_rev U V,hd]
  ring

private theorem side_sq {d : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ σ) (he : ε ≤ 1)
    (h : |d-σ| ≤ ε*σ) : |d^2-σ^2| ≤ 3*ε*σ^2 := by
  have top : d + σ ≤ 3*σ := by
    linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right he hs]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hd hs)]
  rw [mul_comm (d + σ)]
  have hp := (abs_nonneg _).trans h
  refine (mul_le_mul h top (add_nonneg hd hs) hp).trans_eq ?_
  ring

private theorem compare_sides {u w : Point} {U V : ℂ} (b c : ℝ)
    (hs : 0 ≤ σ) (ep : 0 ≤ ε) (he : ε ≤ 1)
    (hu : |‖u‖-σ| ≤ ε*σ) (hw : |‖w‖-σ| ≤ ε*σ)
    (hd : |‖u-w‖-σ| ≤ ε*σ)
    (hU : ‖U‖ = σ) (hV : ‖V‖ = σ) (hD : ‖V-U‖ = σ) :
    |‖b • u + c • w‖^2 - ‖b • U + c • V‖^2| ≤ 16*ε*‖b • U + c • V‖^2 := by
  have a := side_sq (norm_nonneg _) hs he hu
  have d := side_sq (norm_nonneg _) hs he hw
  have e := side_sq (norm_nonneg _) hs he hd
  have cross : |‖u‖^2 + ‖w‖^2 - ‖u-w‖^2 - σ^2| ≤ 9*ε*σ^2 := by
    rw [abs_le] at a d e ⊢
    constructor <;> linarith only [a,d,e]
  have bound : |b*c| ≤ (b^2+c^2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (b+c),sq_nonneg (b-c)]
  have k : 3*(b^2+c^2)+9*|b*c| ≤ 16*(b^2+b*c+c^2) := by
    linarith only [bound,sq_nonneg (b+c),sq_nonneg b,sq_nonneg c]
  rw [equilateral_norm hU hV hD,mix_norm]
  rw [show b^2*‖u‖^2 + c^2*‖w‖^2 + b*c*(‖u‖^2+‖w‖^2-‖u-w‖^2) -
        σ^2*(b^2+b*c+c^2) =
      b^2*(‖u‖^2-σ^2) + c^2*(‖w‖^2-σ^2) +
        b*c*(‖u‖^2+‖w‖^2-‖u-w‖^2-σ^2) by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul (b*c),abs_of_nonneg (sq_nonneg b),
    abs_of_nonneg (sq_nonneg c)]
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg b),
    mul_le_mul_of_nonneg_left d (sq_nonneg c),mul_le_mul_of_nonneg_left cross (abs_nonneg (b*c)),
    mul_le_mul_of_nonneg_right k (show 0 ≤ ε*σ^2 by positivity)]

/-- The spherical normal component of the chord-plane velocity. -/
private theorem normal_component {p u w : Point} {U V : ℂ} (b c : ℝ)
    (hu : |inner ℝ p u| ≤ 2*σ^2) (hw : |inner ℝ p w| ≤ 2*σ^2)
    (hU : ‖U‖ = σ) (hV : ‖V‖ = σ) (hD : ‖V-U‖ = σ) :
    inner ℝ p (b • u+c • w) ^ 2 ≤ 16*σ^2*‖b • U+c • V‖^2 := by
  have a : |inner ℝ p (b • u+c • w)| ≤ (|b|+|c|)*(2*σ^2) := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  have k : (|b|+|c|)^2 ≤ 4*(b^2+b*c+c^2) := by
    have e : (|b|+|c|)^2 + (|b|-|c|)^2 = 2*(b^2+c^2) := by
      rw [show (|b|+|c|)^2 + (|b|-|c|)^2 = 2*(|b|^2+|c|^2) by ring,sq_abs,sq_abs]
    linarith only [e,sq_nonneg (|b|-|c|),sq_nonneg (b+c)]
  have sq := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at sq
  rw [equilateral_norm hU hV hD]
  linarith only [sq,mul_le_mul_of_nonneg_right k (show 0 ≤ σ^4 by positivity)]

private theorem combine_distortion {E Q T X m l : ℝ} (ep : 0 ≤ E) (small : E ≤ 1/50000)
    (size : σ^2 ≤ 16*E) (q : 0 ≤ Q) (t : 0 ≤ T)
    (hl : 1-2*σ^2 ≤ l) (hl' : l ≤ 1) (lp : 0 < l)
    (dev : |X-Q| ≤ 16*(420*E)*Q) (normal : m^2 ≤ 16*σ^2*Q)
    (metric : X = l^2*T + m^2) :
    |Q-T| ≤ 15000*E*T := by
  have lower : 1-4*σ^2 ≤ l^2 := by linarith only [hl,sq_nonneg (l-1)]
  have upper := pow_le_pow_left₀ lp.le hl' 2
  have err := abs_le.mp dev
  have diff : Q-T ≤ 7000*E*Q := by
    linarith only [metric,normal,err.1,mul_le_mul_of_nonneg_right upper t,
      mul_le_mul_of_nonneg_right size q,mul_nonneg ep q]
  have bound : Q ≤ 2*T := by
    linarith only [diff,mul_le_mul_of_nonneg_right small q,q]
  have final := mul_le_mul_of_nonneg_left bound ep
  rw [abs_le]
  constructor
  · linarith only [metric,err.2,mul_le_mul_of_nonneg_right lower t,final,
      mul_le_mul_of_nonneg_right size t,sq_nonneg m,mul_nonneg ep t]
  · linarith only [diff,final,mul_nonneg ep t]

/-- A directional estimate given the differentiated ray identity. -/
theorem chord_differential {p u w v : Point} {U V : ℂ} {E l m : ℝ} (b c : ℝ)
    (hs : 0 ≤ σ) (ep : 0 ≤ E) (small : E ≤ 1/50000) (size : σ^2 ≤ 16*E)
    (hu : |‖u‖-σ| ≤ 420*E*σ) (hw : |‖w‖-σ| ≤ 420*E*σ)
    (hd : |‖u-w‖-σ| ≤ 420*E*σ)
    (hU : ‖U‖ = σ) (hV : ‖V‖ = σ) (hD : ‖V-U‖ = σ)
    (pu : |inner ℝ p u| ≤ 2*σ^2) (pw : |inner ℝ p w| ≤ 2*σ^2)
    (hp : ‖p‖ = 1) (tangent : inner ℝ p v = 0)
    (hl : 1-2*σ^2 ≤ l) (hl' : l ≤ 1) (lp : 0 < l)
    (velocity : b • u + c • w = l • v + m • p) :
    |‖b • U+c • V‖^2-‖v‖^2| ≤ 15000*E*‖v‖^2 := by
  have dev := compare_sides b c hs (by positivity) (by linarith) hu hw hd hU hV hD
  have norm := normal_component b c pu pw hU hV hD
  have z : inner ℝ p (b • u + c • w) = m := by
    rw [velocity,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hp,tangent]
    ring
  rw [z] at norm
  refine combine_distortion ep small size (sq_nonneg _) (sq_nonneg _) hl hl' lp dev norm ?_
  rw [velocity,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm p v,tangent,norm_smul,norm_smul,hp,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs]
  ring

end Thomson.DyadicGeo
