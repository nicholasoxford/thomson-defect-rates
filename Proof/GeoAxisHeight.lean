module

public import GeoFlux

@[expose] public section

/-!
# Infinitesimal rotations and height derivatives

The axes follow the ordered coordinate pairs (0,1), (1,2), (2,0).
For unit p the sum of the three rank-one operators formed from these
generators is the orthogonal projection onto the tangent plane.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter

def generator (a : Fin 3) (p : Point) : Point :=
  ![!₂[-p 1,p 0,0], !₂[0,-p 2,p 1], !₂[p 2,0,-p 0]] a

private theorem inner_triple (u : Point) (x y z : ℝ) :
    inner ℝ u (!₂[x,y,z] : Point) = u 0*x + u 1*y + u 2*z := by
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  rfl

theorem generator_inner (a : Fin 3) (u p : Point) :
    inner ℝ u (generator a p) =
      ![u 1*p 0 - u 0*p 1, u 2*p 1 - u 1*p 2, u 0*p 2 - u 2*p 0] a := by
  fin_cases a
  · change inner ℝ u (!₂[-p 1,p 0,0] : Point) = u 1*p 0 - u 0*p 1
    rw [inner_triple]
    ring
  · change inner ℝ u (!₂[0,-p 2,p 1] : Point) = u 2*p 1 - u 1*p 2
    rw [inner_triple]
    ring
  · change inner ℝ u (!₂[p 2,0,-p 0] : Point) = u 0*p 2 - u 2*p 0
    rw [inner_triple]
    ring

theorem rotD_height (a : Fin 3) (z p : Center) :
    rotD a (height z) p = inner ℝ z.val (generator a p.val) := by
  rw [generator_inner]
  fin_cases a
  · exact (Zonal.height_deriv (a := 0) (b := 1) (by decide) z p).deriv
  · exact (Zonal.height_deriv (a := 1) (b := 2) (by decide) z p).deriv
  · exact (Zonal.height_deriv (a := 2) (b := 0) (by decide) z p).deriv

theorem generator_perp (a : Fin 3) (p : Point) : inner ℝ p (generator a p) = 0 := by
  rw [generator_inner]
  fin_cases a <;> simp [mul_comm]

theorem generator_perp' (a : Fin 3) (p : Point) : inner ℝ (generator a p) p = 0 := by
  rw [real_inner_comm, generator_perp]

theorem generator_sum (p u v : Point) :
    (∑ a : Fin 3, inner ℝ u (generator a p) * inner ℝ v (generator a p)) =
      inner ℝ p p * inner ℝ u v - inner ℝ u p * inner ℝ v p := by
  simp only [generator_inner]
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  simp
  ring

end Thomson.DyadicGeo
