module

public import GeoKernelTransfer

@[expose] public section

/-!
# Interpretation of the derivative estimated by the smoothing argument

Along a sphere-valued path the normal component of a differentiated
tangent field is a scalar multiple of the current center. For a radial
germ this term disappears. The formula below leaves precisely the two
tangential frame terms, and identifies change with the derivative of
the metric error if both fields are parallel at the base point.
-/
noncomputable section
namespace Thomson.DyadicGeo.SourceKernel
open scoped RealInnerProductSpace

private theorem vec_product {u v : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (du : HasDerivAt u a t) (dv : HasDerivAt v b t) :
    HasDerivAt (fun r => DiskMoment.dot (vec (u r)) (vec (v r)))
      (DiskMoment.dot (vec a) (vec (v t)) + DiskMoment.dot (vec (u t)) (vec b)) t := by
  have re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t du).mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t dv)
  have im := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t du).mul
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dv)
  have h : HasDerivAt (fun r => DiskMoment.dot (vec (u r)) (vec (v r)))
      (a.re * (v t).re + (u t).re * b.re + (a.im * (v t).im + (u t).im * b.im)) t :=
    re.add im
  convert h using 1
  simp only [DiskMoment.dot,vec]
  ring

variable {Y : Development} {p u v : ℝ → Point} {t a b : ℝ} {w x y : Point}

theorem coeff_deriv (g : MapGerm Y (p t)) (hp : HasDerivAt p w t)
    (hu : HasDerivAt u (x + a • p t) t) (hv : HasDerivAt v (y + b • p t) t) :
    HasDerivAt (fun r => coeff Y (p r) (u r) (v r))
      (change Y (p t) (u t) (v t) w + coeff Y (p t) x (v t) + coeff Y (p t) (u t) y) t := by
  have du := (g.second.comp_hasDerivAt t hp).clm_apply hu
  have dv := (g.second.comp_hasDerivAt t hp).clm_apply hv
  simp only [Function.comp_apply,map_add,map_smul,g.tangent,smul_zero,add_zero] at du dv
  convert vec_product du dv using 1
  all_goals try rfl
  simp only [change,coeff,DiskMoment.dot,vec,Complex.add_re,Complex.add_im]
  ring

theorem covariant_change (g : MapGerm Y (p t)) (hp : HasDerivAt p w t)
    (hu : HasDerivAt u (a • p t) t) (hv : HasDerivAt v (b • p t) t)
    (tu : ⟪p t,u t⟫ = 0) (tv : ⟪p t,v t⟫ = 0) :
    HasDerivAt (fun r => coeff Y (p r) (u r) (v r) - ⟪u r,v r⟫)
      (change Y (p t) (u t) (v t) w) t := by
  have h := coeff_deriv g hp (x := 0) (y := 0) (a := a) (b := b)
    (by simpa only [zero_add] using hu) (by simpa only [zero_add] using hv)
  have hi := hu.inner ℝ hv
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (p t) (u t),tu,tv] at hi
  simpa [coeff,DiskMoment.dot,vec] using! h.sub hi

end Thomson.DyadicGeo.SourceKernel
