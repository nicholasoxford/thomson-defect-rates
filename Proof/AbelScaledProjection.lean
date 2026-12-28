module

public import AbelExtend
public import AbelInject
public import AbelSecant

@[expose] public section

/-!
# Changing the Abel projection to squared chord coordinates

The square-root distance factors into a universal singular term and the
square root of a continuous secant average. The substitution applies to
arbitrary functions with the same convention for both Bochner integrals.
-/
noncomputable section
namespace Thomson.Email
open Real Set MeasureTheory

variable {h b t y : ℝ}

theorem arcSquared_cont (h : ℝ) : Continuous (arcSquared h) := by
  unfold arcSquared psi
  fun_prop

theorem arcSquared_deriv_extended (hh : 0 < h) (small : h^2*b < 4)
    (ht : 0 < t) (le : t ≤ b) :
    HasDerivAt (arcSquared h) (extendedSlope h b t) t := by
  rw [extendedSlope_eq h le]
  exact arcSquared_deriv hh ht ((mul_le_mul_of_nonneg_left le (sq_nonneg h)).trans_lt small)

theorem arcSquared_strictMono (hh : 0 < h) (small : h^2*b < 4) :
    StrictMonoOn (arcSquared h) (Icc 0 b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 b) (arcSquared_cont h).continuousOn
  intro u hu
  rw [interior_Icc] at hu
  rw [(arcSquared_deriv_extended hh small hu.1 hu.2.le).deriv]
  exact extendedSlope_pos small u

theorem arcSquared_secant (hh : 0 < h) (small : h^2*b < 4)
    (ht : 0 ≤ t) (lt : t < y) (le : y ≤ b) :
    (y-t)*secantAvg (extendedSlope h b) t y = arcSquared h y - arcSquared h t := by
  have der (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun v => arcSquared h (t+v*(y-t)))
        ((y-t)*extendedSlope h b (t+u*(y-t))) u := by
    have pos := sub_pos.mpr lt
    have lo := add_pos_of_nonneg_of_pos ht (mul_pos hu.1 pos)
    have hi : t+u*(y-t) ≤ b := by
      linarith only [le,mul_le_of_le_one_left pos.le hu.2.le]
    have lin := ((hasDerivAt_id' u).mul_const (y-t)).const_add t
    apply ((arcSquared_deriv_extended hh small lo hi).comp u lin).congr_deriv
    ring
  have c : Continuous (fun u : ℝ => arcSquared h (t+u*(y-t))) :=
    (arcSquared_cont h).comp (by fun_prop)
  have cp : Continuous (fun u : ℝ => (y-t)*extendedSlope h b (t+u*(y-t))) :=
    continuous_const.mul ((extendedSlope_cont small).comp (by fun_prop))
  rw [secantAvg,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c.continuousOn der
      (cp.intervalIntegrable 0 1)]
  simp

theorem scaled_projection_of_nonneg (hh : 0 < h) (ht : 0 ≤ t) (lt : t < b)
    (small : h^2*b < 4) (g : ℝ → ℝ) :
    halfAbel (arcSquared h b) g (arcSquared h t) =
      ∫ y in Ioo t b, (√(y-t))⁻¹ *
        (extendedSlope h b y / √(secantAvg (extendedSlope h b) t y) * g (arcSquared h y)) := by
  have mono := (arcSquared_strictMono hh small).mono (Icc_subset_Icc_left ht)
  have img := (arcSquared_cont h).continuousOn.image_Ioo_of_strictMonoOn lt.le mono
  have d (u : ℝ) (hu : u ∈ Ioo t b) :
      HasDerivWithinAt (arcSquared h) (extendedSlope h b u) (Ioo t b) u :=
    (arcSquared_deriv_extended hh small (ht.trans_lt hu.1) hu.2.le).hasDerivWithinAt
  rw [halfAbel,← img,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo d
    (mono.injOn.mono Ioo_subset_Icc_self)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [abs_of_pos (extendedSlope_pos small u),smul_eq_mul,
    ← arcSquared_secant hh small ht hu.1 hu.2.le,Real.sqrt_mul (sub_nonneg.mpr hu.1.le),
    mul_inv_rev,div_eq_mul_inv]
  ring

theorem scaled_projection (hh : 0 < h) (ht : 0 < t) (lt : t < b)
    (small : h^2*b < 4) (g : ℝ → ℝ) :
    halfAbel (arcSquared h b) g (arcSquared h t) =
      ∫ y in Ioo t b, (√(y-t))⁻¹ *
        (extendedSlope h b y / √(secantAvg (extendedSlope h b) t y) * g (arcSquared h y)) :=
  scaled_projection_of_nonneg hh ht.le lt small g

end Thomson.Email
