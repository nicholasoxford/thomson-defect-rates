module

public import CellKernel

@[expose] public section

/-! Absorb the time dilation of the far-field bound into a half-distance
argument of the Coulomb kernel. -/
noncomputable section
namespace Thomson.Competitor.Planar
open Real

def halfPoint (v : Vec) : Vec := (v.1/2, v.2/2)

theorem half_quad (g : Strain) (v : Vec) : quad g (halfPoint v) = quad g v / 4 := by
  dsimp [halfPoint,quad]
  ring

theorem half_gauss (g : Strain) (t : ℝ) (v : Vec) :
    gauss g (t/4) v = gauss g t (halfPoint v) := by
  rw [gauss,gauss,half_quad]
  congr 1
  ring

theorem half_ne {v : Vec} (p : 0 < quad Strain.zero v) : halfPoint v ≠ 0 := by
  intro h
  have e := half_quad Strain.zero v
  rw [h,show quad Strain.zero 0 = 0 by simp [quad_zero]] at e
  linarith only [e,p]

theorem half_price {g : Strain} (hg : g.norm2 ≤ 1/16) {R : ℝ} (r : 0 ≤ R)
    {v : Vec} (p : 0 < quad Strain.zero v) :
    15408 * (R / quad g v) * kernel g (halfPoint v) ≤
      123264 * R * (kernel Strain.zero v)^3 := by
  have h := (quad_bounds hg v).1
  have a : 0 < quad g v := (half_pos p).trans_le h
  have b : √(quad Strain.zero v) ≤ 4*√(quad g v / 4) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith only [p,h]⟩
  have c : (√(quad g v / 4))⁻¹ ≤ 4*(√(quad Strain.zero v))⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_right_comm,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity),one_mul]
    exact b
  have d : R / quad g v ≤ 2*R / quad Strain.zero v := by
    rw [div_le_div_iff₀ a p]
    linarith only [mul_le_mul_of_nonneg_left h r]
  change 15408 * _ * (√(quad g (halfPoint v)))⁻¹ ≤ 123264 * R * ((√(quad Strain.zero v))⁻¹)^3
  rw [half_quad]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 15408)) c
    (by positivity) (by positivity)).trans_eq ?_
  have sq := Real.sq_sqrt p.le
  field_simp
  rw [sq]
  ring

end Thomson.Competitor.Planar

