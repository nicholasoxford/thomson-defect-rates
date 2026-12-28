module

public import GeoStarOrientation

@[expose] public section

/-!
# Determinant transport for a radial projection

Lifting a pair of tangent vectors to the affine face only adds a
multiple of the base ray after rescaling. This makes the determinant
of the lifted pair available without an explicit inverse matrix.
-/
noncomputable section
namespace Thomson.DyadicGeo

theorem volume_add₃ (x y z t : Point) :
    orientedVolume x y (z+t) = orientedVolume x y z + orientedVolume x y t := by
  have e (p : Point) : Function.update ![x,y,z] 2 p = ![x,y,p] := by
    funext i
    fin_cases i <;> rfl
  unfold orientedVolume
  rw [← e,AlternatingMap.map_update_add,e,e]

theorem volume_smul₃ (x y z : Point) (a : ℝ) :
    orientedVolume x y (a • z) = a * orientedVolume x y z := by
  have e (p : Point) : Function.update ![x,y,z] 2 p = ![x,y,p] := by
    funext i
    fin_cases i <;> rfl
  unfold orientedVolume
  rw [← e,AlternatingMap.map_update_smul,e,smul_eq_mul]

theorem volume_add₂ (x y z t : Point) :
    orientedVolume x (y+z) t = orientedVolume x y t + orientedVolume x z t := by
  rw [orientedVolume_last,volume_add₃,orientedVolume_last x y t,orientedVolume_last x z t]
  ring

theorem volume_smul₂ (x y z : Point) (a : ℝ) :
    orientedVolume x (a • y) z = a * orientedVolume x y z := by
  rw [orientedVolume_last,volume_smul₃,orientedVolume_last x y z]
  ring

theorem volume_add₁ (x y z t : Point) :
    orientedVolume (x+y) z t = orientedVolume x z t + orientedVolume y z t := by
  rw [orientedVolume_swap,volume_add₂,orientedVolume_swap x z t,orientedVolume_swap y z t]
  ring

theorem volume_smul₁ (x y z : Point) (a : ℝ) :
    orientedVolume (a • x) y z = a * orientedVolume x y z := by
  rw [orientedVolume_swap,volume_smul₂,orientedVolume_swap x y z]
  ring

theorem volume_zero₂₃ (x y : Point) : orientedVolume x y y = 0 := by
  linarith only [orientedVolume_last x y y]

theorem volume_zero₁₂ (x y : Point) : orientedVolume x x y = 0 := by
  linarith only [orientedVolume_swap x x y]

theorem volume_zero₁₃ (x y : Point) : orientedVolume x y x = 0 := by
  rw [orientedVolume_last,volume_zero₁₂,neg_zero]

theorem volume_lift (p v w : Point) (l m n : ℝ) :
    orientedVolume (l • p) (l • v + m • p) (l • w + n • p) =
      l^3 * orientedVolume p v w := by
  simp only [volume_smul₁,volume_add₂,volume_smul₂,volume_add₃,volume_smul₃,
    volume_zero₁₂,volume_zero₁₃]
  ring

theorem volume_pair (x y z : Point) (b c d k : ℝ) :
    orientedVolume x (b • y + c • z) (d • y + k • z) =
      (b*k-c*d)*orientedVolume x y z := by
  simp only [volume_add₂,volume_smul₂,volume_add₃,volume_smul₃,volume_zero₂₃]
  rw [orientedVolume_last x y z]
  ring

theorem volume_shift (x y z : Point) (b c : ℝ) :
    orientedVolume (x + b • (y-x) + c • (z-x)) (y-x) (z-x) = orientedVolume x y z := by
  simp only [volume_add₁,volume_smul₁,volume_zero₁₂,volume_zero₁₃,mul_zero,add_zero]
  rw [sub_eq_add_neg,sub_eq_add_neg,← neg_one_smul ℝ x]
  simp only [volume_add₂,volume_add₃,volume_smul₂,volume_smul₃,volume_zero₁₂,volume_zero₁₃,
    mul_zero,add_zero]

theorem volume_transport {x y z p v w : Point} {b c d k l m n r s : ℝ}
    (base : l • p = x + r • (y-x) + s • (z-x))
    (first : b • (y-x) + c • (z-x) = l • v + m • p)
    (second : d • (y-x) + k • (z-x) = l • w + n • p) :
    (b*k-c*d) * orientedVolume x y z = l^3 * orientedVolume p v w := by
  rw [← volume_lift p v w l m n,← first,← second,base,volume_pair,volume_shift]

end Thomson.DyadicGeo
