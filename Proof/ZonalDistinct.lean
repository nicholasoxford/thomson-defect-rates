module

public import ZonalDistinctRotation

@[expose] public section

/-!
# Orthogonality of distinct Legendre degrees with arbitrary poles
The three coordinate rotations preserve the round probability law.
Differentiating the integral of each rotation Wronskian gives zero.
The sum of the three identities diagonalizes by the Legendre equation.
-/
noncomputable section
namespace Thomson.Spherical
open MeasureTheory Real Set Legendre RoundCenter AnalyticEnergy
attribute [local instance] sphMeas sphBor

namespace Zonal
variable {a b : Fin 3} (j k : ℕ) (p q : Center)

def first (a b : Fin 3) (j : ℕ) (p x : Center) :=
  D j (height p x)*B a b p x

def second (a b : Fin 3) (j : ℕ) (p x : Center) :=
  DD j (height p x)*B a b p x^2 - D j (height p x)*A a b p x

def W (a b : Fin 3) (j k : ℕ) (p q x : Center) :=
  first a b j p x * L k (height q x) - L j (height p x) * first a b k q x

def comm (a b : Fin 3) (j k : ℕ) (p q x : Center) :=
  second a b j p x * L k (height q x) - L j (height p x) * second a b k q x

theorem second_cont (a b : Fin 3) : Continuous (second a b j p) :=
  (((continuous_DD _).comp (height_cont p)).mul ((B_cont a b p).pow 2)).sub
    (((continuous_D _).comp (height_cont p)).mul (A_cont a b p))

theorem comm_cont (a b : Fin 3) : Continuous (comm a b j k p q) :=
  ((second_cont j p a b).mul ((continuous_L _).comp (height_cont q))).sub
    (((continuous_L _).comp (height_cont p)).mul (second_cont k q a b))

theorem rot_L (h : a ≠ b) (x : Center) :
    HasDerivAt (fun t => L j (height p (act (R h t) x))) (first a b j p x) 0 := by
  have e := (derivative_L j _).comp 0 (height_deriv h p x)
  simp only [act_zero,Function.comp_def] at e
  exact e

theorem rot_first (h : a ≠ b) (x : Center) :
    HasDerivAt (fun t => first a b j p (act (R h t) x)) (second a b j p x) 0 := by
  have e := ((derivative_D j _).comp 0 (height_deriv h p x)).mul (B_deriv h p x)
  simp only [act_zero,Function.comp_def] at e
  apply e.congr_deriv
  unfold second
  ring

theorem rot_W (h : a ≠ b) (x : Center) :
    HasDerivAt (fun t => W a b j k p q (act (R h t) x)) (comm a b j k p q x) 0 := by
  have e := ((rot_first j p h x).mul (rot_L k q h x)).sub
    ((rot_L j p h x).mul (rot_first k q h x))
  simp only [act_zero] at e
  apply e.congr_deriv
  unfold comm
  ring

theorem zero_comm (h : a ≠ b) : (∫ x, comm a b j k p q x ∂round) = 0 := by
  have hp := height_sep h p
  have hq := height_sep h q
  have sep : Sep (fun t x => W a b j k p q (act (R h t) x)) :=
    (((hp.legD j).mul (B_sep h p)).mul (hq.leg k)).sub
      ((hp.leg j).mul ((hq.legD k).mul (B_sep h q)))
  apply sep.stationary (rot_W j k p q h)
  intro t
  have cw : Continuous (W a b j k p q) := by simpa only [act_zero] using sep.cont 0
  have inv := invariant (R h t)
  simp only [act_zero]
  rw [← integral_map inv.measurable.aemeasurable cw.aestronglyMeasurable,inv.map_eq]

/-- The sum of the three second angular derivatives. -/
theorem laplacian (x : Center) :
    second 0 1 j p x + second 1 2 j p x + second 2 0 j p x =
      - (j:ℝ)*((j:ℝ)+1) * L j (height p x) := by
  unfold second
  linear_combination DD j (height p x) * B_sum p x - D j (height p x) * A_sum p x +
    ode j (height p x)

theorem comm_sum (x : Center) :
    comm 0 1 j k p q x + comm 1 2 j k p q x + comm 2 0 j k p q x =
      ((k:ℝ)*((k:ℝ)+1) - (j:ℝ)*((j:ℝ)+1)) *
        (L j (height p x) * L k (height q x)) := by
  unfold comm
  linear_combination L k (height q x) * laplacian j p x -
    L j (height p x) * laplacian k q x

end Zonal
open Zonal

/-- Orthogonality for two arbitrary zonal axes. No basis of spherical
harmonics, addition theorem or assumed spectral completeness is needed. -/
theorem zonal_distinct (j k : ℕ) (p q : Center) (ne : j ≠ k) :
    (∫ x, L j (height p x) * L k (height q x) ∂round) = 0 := by
  have nz : (k:ℝ)*((k:ℝ)+1) - (j:ℝ)*((j:ℝ)+1) ≠ 0 := by
    have nn : (k:ℝ) ≠ (j:ℝ) := by exact_mod_cast ne.symm
    rw [show (k:ℝ)*((k:ℝ)+1) - (j:ℝ)*((j:ℝ)+1) =
      (k-j:ℝ)*(k+j+1:ℝ) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr nn) (by positivity)
  have eq := integral_congr_ae (μ := round)
    (Filter.Eventually.of_forall (comm_sum j k p q))
  have ig (a b : Fin 3) := integrable (μ := round) (comm_cont j k p q a b)
  have ig' : Integrable (fun x => Zonal.comm 0 1 j k p q x + Zonal.comm 1 2 j k p q x) round :=
    (ig 0 1).add (ig 1 2)
  rw [integral_add ig' (ig 2 0),
    integral_add (ig 0 1) (ig 1 2),
    zero_comm j k p q (by decide : (0:Fin 3) ≠ 1),
    zero_comm j k p q (by decide : (1:Fin 3) ≠ 2),
    zero_comm j k p q (by decide : (2:Fin 3) ≠ 0),
    integral_const_mul,zero_add,zero_add] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left nz

end Thomson.Spherical
