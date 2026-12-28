module

public import Mehler
public import MehlerChange
public import AbelSwap

@[expose] public section

/-! # Spherical rows in the Abel projection
This identity gives the Legendre polynomial at the spherical argument
by integrating an ordinary cosine at the half-integer frequency.
-/
noncomputable section
namespace Thomson.Email
open Real Set Legendre MeasureTheory

theorem spherical_wave {h y : ℝ} (hh : 0 < h) (hy : 0 < y) (small : h*y/2 < 1)
    (j : ℕ) :
    (∫ u in Ioo 0 (psi h y), cos ((((j:ℝ)+1/2)*h)*u) * abelK y (xi h u)) =
      π/2 * L j (1-h^2*y^2/2) := by
  simp only [abelK,← div_eq_mul_inv]
  rw [mehler_change hh hy small (fun u => cos ((((j:ℝ)+1/2)*h)*u))]
  have arg : 1-h^2*y^2/2 = 1-2*(h*y/2)^2 := by ring
  rw [arg,← mehler j (by positivity) small]
  apply intervalIntegral.integral_congr
  intro t _
  unfold mehlerFn psi
  have a : ((j:ℝ)+1/2)*h*(2*arcsin (h*(y*sin t)/2)/h) =
      (2*(j:ℝ)+1)*arcsin (h*y/2*sin t) := by
    rw [show h*(y*sin t)/2=h*y/2*sin t by ring]
    field_simp
  dsimp only
  rw [a]

end Thomson.Email
