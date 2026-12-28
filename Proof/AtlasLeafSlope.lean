module

public import AtlasAngle
public import AtlasSegment
public import AtlasOrientation

@[expose] public section

/-! # Slope at the same point of two cylinder maps

The affine rotation prescribed by the tree depends on physical longitude.
In the mixed chart the first-order variation of the angle is z dX.
The quadratic term in X and the scalar arctangent error are the only
remainders in the estimate below.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Jet
open Real
variable {j : Jet} {r u y X x₀ : ℝ}

theorem rotation_eq (j : Jet) (u y : ℝ) :
    j.B u y-j.b = (1+j.b^2)*j.z*(j.a*u+j.c*y) := by
  unfold B db l m
  linear_combination j.z*j.c*y*j.ha - j.z*j.a^2*y*j.hc

theorem Range.rotation_error (h : j.Range) (hu : |u| ≤ r) (hy : |y| ≤ r)
    (eq : j.longitude x₀ u y = X) :
    |(1+j.b^2)*j.z*(X-x₀) - (j.B u y-j.b)| ≤ 1200*r^2 := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hu
  obtain ⟨_,hm,hn,ho⟩ := h.third_bounds
  have hz := h.bounds.1
  have hb := h.b
  have rem : |j.m*u^2 + 2*j.n*u*y + j.o*y^2| ≤ 1200*r^2 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 300*r^2 + 2*300*r*r + 300*r^2 := by gcongr
      _ = _ := by ring
  rw [j.rotation_eq,←mul_sub,←eq,longitude,
    show x₀+j.a*u+j.c*y+(j.m*u^2+2*j.n*u*y+j.o*y^2)/2-x₀-(j.a*u+j.c*y)
      = (j.m*u^2+2*j.n*u*y+j.o*y^2)/2 by ring,
    abs_mul,abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ 1+j.b^2),
    ← sq_abs j.b,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ (1+(1/2:ℝ)^2)*1*(1200*r^2/2) := by gcongr
    _ ≤ _ := by linarith only [sq_nonneg r]


theorem Range.rotation (h : j.Range) (hu : |u| ≤ r) (hy : |y| ≤ r)
    (hr : r ≤ 1/10000) (eq : j.longitude x₀ u y = X) :
    |arctan (j.B u y) - (arctan j.b + j.z*(X-x₀))| ≤ 10^6*r^2 := by
  obtain ⟨hl,hm,_,_⟩ := h.third_bounds
  have d : |j.B u y-j.b| ≤ 600*r := by
    rw [B,add_sub_cancel_left,db]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 300*r + 300*r := by gcongr
      _ = _ := by ring
  have b : |j.B u y| ≤ 1 := by
    have t := abs_add_le (j.B u y-j.b) j.b
    rw [sub_add_cancel] at t
    linarith only [t,d,h.b,hr]
  have e := to_angle (h.b.trans (by norm_num)) b
  have f := h.rotation_error hu hy eq
  rw [mul_assoc (1+j.b^2) j.z] at f
  have t := abs_sub_le ((1+j.b^2)*(arctan (j.B u y)-arctan j.b))
    (j.B u y-j.b) ((1+j.b^2)*j.z*(X-x₀))
  rw [abs_sub_comm (j.B u y-j.b),mul_assoc (1+j.b^2) j.z,←mul_sub,sub_sub,
    abs_mul,abs_of_pos (by positivity : 0 < 1+j.b^2)] at t
  refine (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg j.b))).trans
    (t.trans ?_)
  linarith only [e,f,pow_le_pow_left₀ (abs_nonneg _) d 2,sq_nonneg r]

end Thomson.Competitor.Cylinder.Jet

