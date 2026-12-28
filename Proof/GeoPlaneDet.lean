module

public import GeoGreenDisk

@[expose] public section

/-!
# Area loss from two-sided squared length control

The two diagonals bound the mixed inner product. Positivity of the
Jacobian fixes the sign when taking the square root of the Gram
determinant. This estimate also applies when the error is large.
-/
noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green

theorem area_of_metric {D : ℝ} (nn : 0 ≤ D) (A : Plane →L[ℝ] Plane)
    (orient : 0 < det (A e₁) (A e₂))
    (metric : ∀ v, |sq (A v)-sq v| ≤ D*sq v) :
    1-2*D ≤ det (A e₁) (A e₂) := by
  rcases le_or_gt (1:ℝ) (2*D) with big | small
  · exact (sub_nonpos.mpr big).trans orient.le
  have one : sq e₁ = 1 := by norm_num [sq,e₁]
  have two : sq e₂ = 1 := by norm_num [sq,e₂]
  have plus : sq (e₁+e₂) = 2 := by norm_num [sq,e₁,e₂]
  have minus : sq (e₁-e₂) = 2 := by norm_num [sq,e₁,e₂]
  have a := metric e₁
  have b := metric e₂
  have c := metric (e₁+e₂)
  have d := metric (e₁-e₂)
  rw [one,abs_le] at a
  rw [two,abs_le] at b
  rw [plus,abs_le,map_add] at c
  rw [minus,abs_le,map_sub] at d
  let u := A e₁
  let v := A e₂
  have xy : 4 * dot u v = sq (A e₁ + A e₂)-sq (A e₁ - A e₂) := by
    simp only [u,v,dot,sq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    ring
  have mix : |dot u v| ≤ D := abs_le.mpr
    ⟨by linarith only [xy,c,d],by linarith only [xy,c,d]⟩
  have mix2 := pow_le_pow_left₀ (abs_nonneg _) mix 2
  rw [sq_abs] at mix2
  have xl : 1-D ≤ sq u := by unfold u; linarith only [a]
  have yl : 1-D ≤ sq v := by unfold v; linarith only [b]
  have gram : det u v ^ 2 + dot u v ^ 2 = sq u * sq v := by
    unfold det dot sq
    ring
  have low := mul_le_mul xl yl (by linarith only [small])
    (by linarith only [small,xl])
  change _ ≤ det u v
  apply (sq_le_sq₀ (by linarith only [small]) orient.le).mp
  linarith only [mix2,gram,low,mul_nonneg nn (sub_nonneg.mpr small.le)]

end Thomson.DyadicGeo.DiskMoment.Green
