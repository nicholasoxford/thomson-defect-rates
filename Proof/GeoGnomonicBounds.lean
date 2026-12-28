module

public import GeoGnomonicJet

@[expose] public section

/-!
# Distance comparison in gnomonic coordinates

On a disk of Euclidean radius one, the inverse chart is Lipschitz with
constant three, using the product metric on the coordinate plane.
-/
noncomputable section
namespace Thomson.DyadicGeo.Gnomonic
open DiskMoment
open scoped RealInnerProductSpace

variable {o : Center} (F : Gnomonic o)

theorem plane_lower (x : Plane) : ‖x‖ ^ 2 ≤ DiskMoment.sq x := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,DiskMoment.sq]
  rcases le_total |x.1| |x.2| with h | h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem plane_upper (x : Plane) : DiskMoment.sq x ≤ 2 * ‖x‖ ^ 2 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,DiskMoment.sq,two_mul]
  apply add_le_add
  · exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2)
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2)

theorem sky_dist (x y : Plane) :
    DiskMoment.sq (x-y) = (‖F.affine x‖-‖F.affine y‖)^2 +
      ‖F.affine x‖*‖F.affine y‖*dist (F.sky x) (F.sky y)^2 := by
  have eq : F.lift (x-y) = F.affine x - F.affine y := by
    rw [affine,affine,map_sub,add_sub_add_left_eq_sub]
  have ip : ⟪F.affine x,F.affine y⟫ =
      ‖F.affine x‖ * (‖F.affine y‖ * ⟪(F.sky x).val,(F.sky y).val⟫) := by
    rw [← real_inner_smul_right,← real_inner_smul_left,F.affine_sky,F.affine_sky]
  have d : dist (F.sky x) (F.sky y) = dist (F.sky x).val (F.sky y).val := rfl
  rw [← F.lift_sq,eq,norm_sub_sq_real,ip,d,dist_eq_norm,norm_sub_sq_real,
    (F.sky x).property,(F.sky y).property]
  ring

theorem sky_lipschitz : LipschitzWith 2 F.sky := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have a := one_le_mul_of_one_le_of_one_le (F.affine_ge x) (F.affine_ge y)
  rw [NNReal.coe_ofNat]
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  have b := plane_upper (x-y)
  rw [← dist_eq_norm,F.sky_dist] at b
  linarith only [b,sq_nonneg (‖F.affine x‖-‖F.affine y‖),
    mul_le_mul_of_nonneg_right a (sq_nonneg (dist (F.sky x) (F.sky y))),sq_nonneg (dist x y)]

theorem sky_lower {x y : Plane} (hx : DiskMoment.sq x ≤ 1) (hy : DiskMoment.sq y ≤ 1) :
    dist x y ≤ 3 * dist (F.sky x) (F.sky y) := by
  have bound : ‖F.affine x‖*‖F.affine y‖ ≤ 2 := by
    linarith only [F.affine_sq x,F.affine_sq y,hx,hy,sq_nonneg (‖F.affine x‖-‖F.affine y‖)]
  have height : |⟪o.val,(F.sky x).val⟫ - ⟪o.val,(F.sky y).val⟫| ≤ dist (F.sky x) (F.sky y) := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [o.property,one_mul]; rfl)
  rw [F.sky_height,F.sky_height] at height
  have diff : |‖F.affine x‖-‖F.affine y‖| ≤ 2 * dist (F.sky x) (F.sky y) := by
    have nx := F.affine_pos x
    have ny := F.affine_pos y
    have eq : (‖F.affine x‖-‖F.affine y‖) =
        -(‖F.affine x‖*‖F.affine y‖*(‖F.affine x‖⁻¹ - ‖F.affine y‖⁻¹)) := by field_simp; ring
    rw [eq,abs_neg,abs_mul,abs_of_pos (mul_pos nx ny)]
    exact mul_le_mul bound height (abs_nonneg _) (by norm_num)
  have dsq := pow_le_pow_left₀ (abs_nonneg _) diff 2
  rw [sq_abs] at dsq
  have lo := plane_lower (x-y)
  rw [← dist_eq_norm,F.sky_dist] at lo
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  linarith only [lo,dsq,mul_le_mul_of_nonneg_right bound (sq_nonneg (dist (F.sky x) (F.sky y))),
    sq_nonneg (dist (F.sky x) (F.sky y))]

end Thomson.DyadicGeo.Gnomonic
