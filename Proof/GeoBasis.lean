module

public import GeoMeridian
public import GeoAxisHeight
public import GeoAxis

@[expose] public section

/-!
# The rotation axes in the orthonormal frame of a latitude

The coordinate normal can take either sign to account for the orientation
of the orthogonal map taking the chosen pole to the first axis.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real Spherical RoundCenter

structure TangentBasis (p : Center) (x y : Point) : Prop where
  xx : inner ℝ x x = 1
  yy : inner ℝ y y = 1
  yx : inner ℝ y x = 0
  xp : inner ℝ x p.val = 0
  yp : inner ℝ y p.val = 0

theorem latitude_basis (z : Center) {θ : ℝ} (hθ : 0 < sin θ) (t : ℝ) :
    TangentBasis (latitude z (cos θ) t) (colat z θ t) (east z t) := by
  constructor <;>
    simp only [colat,east,latitude_cos_val z hθ,LinearIsometryEquiv.inner_map_map,
      PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three] <;>
    simp
  all_goals first
    | ring1
    | linear_combination (cos θ)^2 * (sin_sq_add_cos_sq t) + (sin_sq_add_cos_sq θ)
    | linear_combination (sin_sq_add_cos_sq t)
    | linear_combination (cos θ * sin θ) * (sin_sq_add_cos_sq t)

def normalAxis (p : Point) (sign : ℝ) (a : Fin 3) := sign * ![p 2,p 0,p 1] a

theorem generator_normal (p v : Point) (sign : ℝ) :
    ∑ a, inner ℝ v (generator a p) * normalAxis p sign a = 0 := by
  simp [Fin.sum_univ_three,generator_inner,normalAxis]
  ring

def TangentBasis.axes {p : Center} {x y : Point} (h : TangentBasis p x y) (sign : ℝ) : Axes where
  x a := -inner ℝ y (generator a p.val)
  y a := inner ℝ x (generator a p.val)
  z := normalAxis p.val sign
  xx := by
    simp only [sq,neg_mul_neg]
    rw [generator_sum,real_inner_self_eq_norm_sq,p.property,h.yy,h.yp]
    norm_num
  yy := by
    simp only [sq]
    rw [generator_sum,real_inner_self_eq_norm_sq,p.property,h.xx,h.xp]
    norm_num
  xy := by
    simp only [neg_mul,Finset.sum_neg_distrib]
    rw [generator_sum,h.yx,h.xp]
    ring
  xz := by simp only [neg_mul,Finset.sum_neg_distrib,generator_normal,neg_zero]
  yz := generator_normal _ _ _

theorem latitude_direction (z : Center) {θ : ℝ} (hθ : 0 < sin θ) (t sign : ℝ) (a : Fin 3) :
    rotD a (height z) (latitude z (cos θ) t) = -sin θ * ((latitude_basis z hθ t).axes sign).y a := by
  rw [rotD_height,← latitude_colat_axis z hθ t,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,generator_perp]
  simp only [TangentBasis.axes]
  ring

end Thomson.DyadicGeo

