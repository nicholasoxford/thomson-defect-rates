module

public import AtlasCylinder

@[expose] public section

/-! # Exact quadratic remainder in the leaf metric

Write z for the center height and p=1-z². On each ray (u,Y)=r(x,y)
both metric residuals have no constant or linear term.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder

structure Jet where
  z : ℝ
  p : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  hp : p = 1-z^2
  pos : 0 < p
  ha : p*a^2 = 1+b^2
  hc : p*c = b

namespace Jet
open Real

def ofAngle (z α : ℝ) (hz : 0 < 1-z^2) (hα : 0 < cos α) : Jet where
  z := z
  p := 1-z^2
  a := (√(1-z^2) * cos α)⁻¹
  b := tan α
  c := tan α/(1-z^2)
  hp := rfl
  pos := hz
  ha := by
    rw [inv_pow,mul_pow,sq_sqrt hz.le,tan_eq_sin_div_cos]
    field_simp
    linarith only [sin_sq_add_cos_sq α]
  hc := by field_simp

variable (j : Jet)

def l := j.z*j.a*(1+j.b^2)
def m := j.z*j.b*j.a^2
def n := j.z*j.a^3
def o := j.z*j.c*(j.a^2+2/j.p)

def potential (x₀ u Y : ℝ) :=
  x₀*Y + (j.b*u^2+2*j.a*u*Y+j.c*Y^2)/2 +
    (j.l*u^3+3*j.m*u^2*Y+3*j.n*u*Y^2+j.o*Y^3)/6

def longitude (x₀ u Y : ℝ) :=
  x₀+j.a*u+j.c*Y+(j.m*u^2+2*j.n*u*Y+j.o*Y^2)/2
def ordinate (u Y : ℝ) :=
  j.b*u+j.a*Y+(j.l*u^2+2*j.m*u*Y+j.n*Y^2)/2

def da (x y : ℝ) := j.m*x+j.n*y
def db (x y : ℝ) := j.l*x+j.m*y
def dc (x y : ℝ) := j.n*x+j.o*y

def A (u Y : ℝ) := j.a+j.da u Y
def B (u Y : ℝ) := j.b+j.db u Y
def C (u Y : ℝ) := j.c+j.dc u Y
def P (Y : ℝ) := 1-(j.z+Y)^2


theorem firstE (x y : ℝ) :
    2*j.p*j.a*j.da x y-2*j.b*j.db x y-2*j.z*y*j.a^2 = 0 := by
  unfold da db l m n
  linear_combination (2*j.z*j.a*(j.b*x+j.a*y))*j.ha

theorem firstF (x y : ℝ) :
    j.p*j.dc x y-j.db x y-2*j.z*y*j.c = 0 := by
  have aux : j.p*(2/j.p)=2 := by have := j.pos; field_simp
  unfold dc db l m n o
  linear_combination j.z*j.a*x*j.ha + j.z*j.a^2*y*j.hc + j.z*j.c*y*aux

theorem changeP (r y : ℝ) : j.P (r*y) = j.p - 2*j.z*r*y - (r*y)^2 := by
  rw [P,j.hp]
  ring

theorem remainderE (r x y : ℝ) :
    resE (j.P (r*y)) (j.A (r*x) (r*y)) (j.B (r*x) (r*y)) =
    r^2 * (j.p*(j.da x y)^2 - (j.db x y)^2 -
      2*j.z*y*j.da x y*(j.a+j.A (r*x) (r*y)) - y^2*(j.A (r*x) (r*y))^2) := by
  rw [resE,changeP,A,B,show j.da (r*x) (r*y) = r*j.da x y by unfold da; ring,
    show j.db (r*x) (r*y) = r*j.db x y by unfold db; ring]
  linear_combination j.ha + r * j.firstE x y

theorem remainderF (r x y : ℝ) :
    resF (j.P (r*y)) (j.B (r*x) (r*y)) (j.C (r*x) (r*y)) =
    r^2 * (-(2*j.z*y*j.dc x y) - y^2*j.C (r*x) (r*y)) := by
  rw [resF,changeP,C,B,show j.dc (r*x) (r*y) = r*j.dc x y by unfold dc; ring,
    show j.db (r*x) (r*y) = r*j.db x y by unfold db; ring]
  linear_combination j.hc + r * j.firstF x y

end Jet
end Thomson.Competitor.Cylinder

