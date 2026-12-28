module

public import AtlasDifference
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Mixed differences for the Coulomb kernel

The data record squared distance and the five partials needed for two
derivatives in x and one in y. The comparison estimate subtracts the
derivatives before taking an absolute value, preserving cancellation
between the two kernels.
-/
noncomputable section
namespace Thomson.Competitor
open Real Set

structure CoulombJet where
  q : ℝ → ℝ → ℝ
  qx : ℝ → ℝ → ℝ
  qxx : ℝ → ℝ → ℝ
  qy : ℝ → ℝ → ℝ
  qxy : ℝ → ℝ → ℝ
  qxxy : ℝ → ℝ → ℝ
  pos : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, 0 < q x y
  dx : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => q s y) (qx x y) x
  dxx : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun s => qx s y) (qxx x y) x
  dy : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    HasDerivAt (q x) (qy x y) y
  dxy : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    HasDerivAt (qx x) (qxy x y) y
  dxxy : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    HasDerivAt (qxx x) (qxxy x y) y

namespace CoulombJet
variable (a : CoulombJet)

def value (x y : ℝ) := (√(a.q x y))⁻¹

def first (x y : ℝ) := (-1/2) * a.qx x y / (√(a.q x y))^3

def second (x y : ℝ) :=
  (3/4) * (a.qx x y)^2 / (√(a.q x y))^5 - (1/2) * a.qxx x y / (√(a.q x y))^3

def mixed (x y : ℝ) :=
  (-15/8) * (a.qx x y)^2 * a.qy x y / (√(a.q x y))^7 +
  (3/4) * (2 * a.qx x y * a.qxy x y + a.qxx x y * a.qy x y) / (√(a.q x y))^5 -
  (1/2) * a.qxxy x y / (√(a.q x y))^3

def difference :=
  (a.value 1 1 + a.value (-1) 1 - 2*a.value 0 1) -
  (a.value 1 0 + a.value (-1) 0 - 2*a.value 0 0)

theorem value_dx (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => a.value s y) (a.first x y) x := by
  have p := a.pos x hx y hy
  have d := (a.dx x hx y hy).sqrt p.ne'
  apply (d.inv (sqrt_pos.mpr p).ne').congr_deriv
  unfold first
  ring

theorem first_dx (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => a.first s y) (a.second x y) x := by
  have p := a.pos x hx y hy
  have s := sqrt_pos.mpr p
  have d := (a.dx x hx y hy).sqrt p.ne'
  apply (((a.dxx x hx y hy).const_mul (-1/2)).fun_div (d.fun_pow 3)
    (pow_ne_zero _ s.ne')).congr_deriv
  unfold second
  field_simp
  ring

theorem second_dy (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (a.second x) (a.mixed x y) y := by
  have p := a.pos x hx y hy
  have s := sqrt_pos.mpr p
  have d := (a.dy x hx y hy).sqrt p.ne'
  have left := (((a.dxy x hx y hy).fun_pow 2).const_mul (3/4)).fun_div (d.fun_pow 5)
    (pow_ne_zero _ s.ne')
  have right := ((a.dxxy x hx y hy).const_mul (1/2)).fun_div (d.fun_pow 3)
    (pow_ne_zero _ s.ne')
  apply (left.sub right).congr_deriv
  unfold mixed
  field_simp
  ring

theorem difference_bound {C : ℝ}
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |a.mixed x y| ≤ C) :
    |a.difference| ≤ 2*C :=
  mixed_difference a.value_dx a.first_dx a.second_dy bound

theorem difference_sub_bound (b : CoulombJet) {C : ℝ}
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |a.mixed x y - b.mixed x y| ≤ C) :
    |a.difference - b.difference| ≤ 2*C := by
  let F := fun x y => a.value x y - b.value x y
  have eq : a.difference - b.difference =
      (F 1 1 + F (-1) 1 - 2*F 0 1) - (F 1 0 + F (-1) 0 - 2*F 0 0) := by
    unfold difference F
    ring
  rw [eq]
  exact mixed_difference (F := F) (G := fun x y => a.first x y - b.first x y)
    (H := fun x y => a.second x y - b.second x y)
    (T := fun x y => a.mixed x y - b.mixed x y)
    (fun x hx y hy => (a.value_dx x hx y hy).sub (b.value_dx x hx y hy))
    (fun x hx y hy => (a.first_dx x hx y hy).sub (b.first_dx x hx y hy))
    (fun x hx y hy => (a.second_dy x hx y hy).sub (b.second_dy x hx y hy)) bound

end CoulombJet
end Thomson.Competitor

