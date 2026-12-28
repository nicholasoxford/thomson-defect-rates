module

public import AtlasShift
public import AtlasBulk

@[expose] public section

/-! # Balancing translations with a midpoint identity

In mixed coordinates the edge may be curved. Its endpoint increment
depends only on the two endpoints. We match the unrounded gradients at
their arithmetic mean. The trapezoid error of the gradient of a cubic
is then an explicit cubic term, independent of the translation.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

namespace Jet

def third (j : Jet) (r s : ℝ) :=
  j.l*r^3+3*j.m*r^2*s+3*j.n*r*s^2+j.o*s^3

def increment (j : Jet) (x₀ u y r s w : ℝ) (τ : Vec) :=
  j.shifted x₀ (u+w*r/2) (y+w*s/2) τ -
    j.shifted x₀ (u-w*r/2) (y-w*s/2) τ

set_option maxHeartbeats 800000 in
theorem midpoint (j : Jet) (x₀ u y r s w : ℝ) (τ : Vec) :
    j.increment x₀ u y r s w τ =
      w*(j.tangent x₀ u y r s τ + w^2/24*j.third r s) := by
  unfold increment shifted potential tangent longitude ordinate third
  ring

theorem shift_increment (j : Jet) (x₀ u y r s w h : ℝ) (τ : Vec) (i : Index) :
    j.increment x₀ u y r s w (h • node i) =
      j.increment x₀ u y r s w τ +
        w*price r (-(r*j.B (u-τ.1) y) - s*j.A (u-τ.1) y)
          ((r*j.l+s*j.m)/2) τ h i := by
  rw [midpoint,midpoint,j.response x₀ u y r s τ (h • node i)]
  simp only [price,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Jet

structure Chord where
  first : Jet
  second : Jet
  x₁ : ℝ
  x₂ : ℝ
  u : ℝ
  y₁ : ℝ
  y₂ : ℝ
  r : ℝ
  s : ℝ
  w : ℝ
  τ : Vec
  base : first.longitude x₁ (u-τ.1) y₁ = second.longitude x₂ u y₂
  height : first.ordinate (u-τ.1) y₁ + τ.2 = second.ordinate u y₂

namespace Chord
variable (e : Chord)

def diff (τ : Vec) :=
  e.first.increment e.x₁ e.u e.y₁ e.r e.s e.w τ -
  e.second.increment e.x₂ e.u e.y₂ e.r e.s e.w 0

def residual := e.w^2/24 * (e.first.third e.r e.s - e.second.third e.r e.s)

theorem centered : e.diff e.τ = e.w * e.residual := by
  rw [diff,Jet.midpoint,Jet.midpoint,residual,Jet.tangent,Jet.tangent,e.base,e.height]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,add_zero]
  ring

def a := e.first.A (e.u-e.τ.1) e.y₁
def b := e.first.B (e.u-e.τ.1) e.y₁
def coeff := -(e.r*e.b) - e.s*e.a
def quadratic := (e.r*e.first.l+e.s*e.first.m)/2

theorem reduced (h : ℝ) (i : Index) :
    e.diff (h • node i) = e.w * (e.residual + price e.r e.coeff e.quadratic e.τ h i) := by
  rw [mul_add,← e.centered,diff,diff,e.first.shift_increment _ _ _ _ _ _ h e.τ i]
  unfold coeff a b quadratic
  ring

end Chord
end Thomson.Competitor.Cylinder

