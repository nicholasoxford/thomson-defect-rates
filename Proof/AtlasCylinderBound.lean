module

public import AtlasCylinderArea
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Chord displacement for longitude-height coordinates

The factor four holds in the maximum norm on the plane, including on a
slightly enlarged strip. We separate the radius and angular terms in
the squared distance before estimating them.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Set RoundCenter DyadicGeo

private theorem ring_bounds {a : ℝ} (ha : |a| ≤ 19/20) :
    latClamp a = a ∧ 3/10 ≤ latRadius a ∧ latRadius a ≤ 1 := by
  have e := latClamp_eq (h := a) ⟨by linarith only [abs_le.mp ha],by linarith only [abs_le.mp ha]⟩
  have low : a^2 ≤ (19/20:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  refine ⟨e,?_,?_⟩
  · rw [latRadius,e]
    exact le_sqrt_of_sq_le (by linarith only [low])
  · rw [latRadius,e]
    exact sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

private theorem ring_displacement {a b : ℝ} (ha : |a| ≤ 19/20) (hb : |b| ≤ 19/20) :
    |latRadius a-latRadius b| ≤ 19/6*|a-b| := by
  obtain ⟨xa,la,_⟩ := ring_bounds ha
  obtain ⟨xb,lb,_⟩ := ring_bounds hb
  have eq : (latRadius a-latRadius b)*(latRadius a+latRadius b) = (a-b)*(-(a+b)) := by
    rw [mul_comm,←sq_sub_sq,latRadius_sq,latRadius_sq,xa,xb]
    ring
  have pos : 0 < latRadius a+latRadius b := by linarith only [la,lb]
  apply le_of_mul_le_mul_right _ pos
  rw [←abs_of_pos pos,←abs_mul,eq,abs_mul,abs_neg,abs_of_pos pos]
  have sum := (abs_add_le a b).trans (add_le_add ha hb)
  have bound : |a+b| ≤ 19/6*(latRadius a+latRadius b) := by
    linarith only [sum,la,lb]
  exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans_eq (by ring)

private theorem angular (r s x y : ℝ) :
    (r*cos x-s*cos y)^2+(r*sin x-s*sin y)^2 =
    (r-s)^2 + r*s*((cos x-cos y)^2+(sin x-sin y)^2) := by
  linear_combination (r^2-r*s) * sin_sq_add_cos_sq x + (s^2-r*s) * sin_sq_add_cos_sq y

theorem chart_chord_sq (z : Center) (p q : ℝ × ℝ) :
    dist (chart z p) (chart z q) ^ 2 =
    (latClamp p.2-latClamp q.2)^2 + (latRadius p.2-latRadius q.2)^2 +
      latRadius p.2*latRadius q.2*((cos p.1-cos q.1)^2+(sin p.1-sin q.1)^2) := by
  change dist (latitude z p.2 p.1).val (latitude z q.2 q.1).val ^ 2 = _
  rw [← (latitudeAxis z).isometry.dist_eq]
  change dist (act (latitudeAxis z) (latitude z p.2 p.1)).val
    (act (latitudeAxis z) (latitude z q.2 q.1)).val ^ 2 = _
  rw [latitude_coordinates,latitude_coordinates,dist_eq_norm,EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  change ‖latClamp p.2-latClamp q.2‖^2 +
    ‖latRadius p.2*cos p.1-latRadius q.2*cos q.1‖^2 +
    ‖latRadius p.2*sin p.1-latRadius q.2*sin q.1‖^2 = _
  simp only [Real.norm_eq_abs,sq_abs]
  rw [add_assoc,angular,←add_assoc]

theorem chart_chord (z : Center) {p q : ℝ × ℝ}
    (hp : |p.2| ≤ 19/20) (hq : |q.2| ≤ 19/20) :
    dist (chart z p) (chart z q) ≤ 4*dist p q := by
  obtain ⟨ep,lp,up⟩ := ring_bounds hp
  obtain ⟨eq,lq,uq⟩ := ring_bounds hq
  have x : |p.1-q.1| ≤ dist p q := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have y : |p.2-q.2| ≤ dist p q := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right _ _
  have sq {u v : ℝ} (le : |u| ≤ v) : u^2 ≤ v^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) le 2
  have a := sq ((abs_cos_sub_cos_le p.1 q.1).trans x)
  have b := sq ((abs_sin_sub_sin_le p.1 q.1).trans x)
  have r := sq ((ring_displacement hp hq).trans
    (mul_le_mul_of_nonneg_left y (by norm_num)))
  have rs : latRadius p.2*latRadius q.2 ≤ 1 :=
    (mul_le_of_le_one_left (by linarith only [lq]) up).trans uq
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 4*dist p q)).mp
  rw [chart_chord_sq,ep,eq]
  apply (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) rs)).trans
  linarith only [sq y,a,b,r,sq_nonneg (dist p q)]

end Thomson.Competitor.Cylinder
