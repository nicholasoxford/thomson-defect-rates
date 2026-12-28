module

public import AtlasEdgeChain

@[expose] public section

/-!
# Taylor identities for the two generating functions on a joined edge

All displacements are in the unchanged mixed chart, relative to the
arithmetic midpoint of the endpoints. A cubic has affine Hessian. The
gradient increment therefore uses the average of the Hessians, and the
potential increment uses their weighted average with weights 2 and 1.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

def secondForm (a b c x y : ℝ) := x*(b*x+a*y)+y*(a*x+c*y)

namespace Jet
variable (j : Jet) (x₀ u v x y : ℝ)

theorem taylor_ordinate :
    j.ordinate (u+x) (v+y) - j.ordinate u v =
      ((j.B u v+j.B (u+x) (v+y))*x+(j.A u v+j.A (u+x) (v+y))*y)/2 := by
  unfold ordinate B A db da
  ring

theorem taylor_longitude :
    j.longitude x₀ (u+x) (v+y) - j.longitude x₀ u v =
      ((j.A u v+j.A (u+x) (v+y))*x+(j.C u v+j.C (u+x) (v+y))*y)/2 := by
  unfold longitude A C da dc
  ring

theorem taylor :
    j.potential x₀ (u+x) (v+y) - j.potential x₀ u v =
      j.ordinate u v*x+j.longitude x₀ u v*y +
      (2*secondForm (j.A u v) (j.B u v) (j.C u v) x y +
        secondForm (j.A (u+x) (v+y)) (j.B (u+x) (v+y)) (j.C (u+x) (v+y)) x y)/6 := by
  unfold potential ordinate longitude secondForm A B C da db dc
  ring

end Jet

namespace Chord

variable (e : Chord)

def Hessian (E : ℝ) : Prop :=
  |e.a-e.second.A e.u e.y₂| ≤ E ∧
  |e.b-e.second.B e.u e.y₂| ≤ E ∧
  |e.first.C (e.u-e.τ.1) e.y₁-e.second.C e.u e.y₂| ≤ E

def glue (σ : Vec) (x y : ℝ) :=
  e.first.shifted e.x₁ (e.u+x) (e.y₁+y) σ - e.second.potential e.x₂ (e.u+x) (e.y₂+y)

def dU (σ : Vec) (x y : ℝ) :=
  e.first.ordinate (e.u+x-σ.1) (e.y₁+y)+σ.2-e.second.ordinate (e.u+x) (e.y₂+y)
def dY (σ : Vec) (x y : ℝ) :=
  e.first.longitude e.x₁ (e.u+x-σ.1) (e.y₁+y)-e.second.longitude e.x₂ (e.u+x) (e.y₂+y)
def dA (σ : Vec) (x y : ℝ) :=
  e.first.A (e.u+x-σ.1) (e.y₁+y)-e.second.A (e.u+x) (e.y₂+y)
def dB (σ : Vec) (x y : ℝ) :=
  e.first.B (e.u+x-σ.1) (e.y₁+y)-e.second.B (e.u+x) (e.y₂+y)
def dC (σ : Vec) (x y : ℝ) :=
  e.first.C (e.u+x-σ.1) (e.y₁+y)-e.second.C (e.u+x) (e.y₂+y)

variable (σ : Vec) (x y : ℝ)

theorem dU_step :
    e.dU σ x y - e.dU σ 0 0 =
      ((e.dB σ 0 0+e.dB σ x y)*x + (e.dA σ 0 0+e.dA σ x y)*y)/2 := by
  simp only [dU,dB,dA,add_zero,show e.u+x-σ.1=e.u-σ.1+x by ring]
  linear_combination e.first.taylor_ordinate (e.u-σ.1) e.y₁ x y -
    e.second.taylor_ordinate e.u e.y₂ x y

theorem dY_step :
    e.dY σ x y - e.dY σ 0 0 =
      ((e.dA σ 0 0+e.dA σ x y)*x + (e.dC σ 0 0+e.dC σ x y)*y)/2 := by
  simp only [dY,dA,dC,add_zero,show e.u+x-σ.1=e.u-σ.1+x by ring]
  linear_combination e.first.taylor_longitude e.x₁ (e.u-σ.1) e.y₁ x y -
    e.second.taylor_longitude e.x₂ e.u e.y₂ x y

theorem glue_step :
    e.glue σ x y - e.glue σ 0 0 =
      e.dU σ 0 0*x+e.dY σ 0 0*y +
      (2*secondForm (e.dA σ 0 0) (e.dB σ 0 0) (e.dC σ 0 0) x y +
        secondForm (e.dA σ x y) (e.dB σ x y) (e.dC σ x y) x y)/6 := by
  have h₁ := e.first.taylor e.x₁ (e.u-σ.1) e.y₁ x y
  have h₂ := e.second.taylor e.x₂ e.u e.y₂ x y
  simp only [glue,Jet.shifted,dU,dY,dA,dB,dC,add_zero,show e.u+x-σ.1=e.u-σ.1+x by ring]
  unfold secondForm at *
  linear_combination h₁ - h₂

theorem dA_step :
    e.dA σ x y = (e.a-e.second.A e.u e.y₂) - e.first.m*(σ.1-e.τ.1) +
      (e.first.m-e.second.m)*x + (e.first.n-e.second.n)*y := by
  unfold dA a Jet.A Jet.da
  ring

theorem dB_step :
    e.dB σ x y = (e.b-e.second.B e.u e.y₂) - e.first.l*(σ.1-e.τ.1) +
      (e.first.l-e.second.l)*x + (e.first.m-e.second.m)*y := by
  unfold dB b Jet.B Jet.db
  ring

theorem dC_step :
    e.dC σ x y = (e.first.C (e.u-e.τ.1) e.y₁-e.second.C e.u e.y₂) -
      e.first.n*(σ.1-e.τ.1) + (e.first.n-e.second.n)*x + (e.first.o-e.second.o)*y := by
  unfold dC Jet.C Jet.dc
  ring

theorem dU_mid :
    e.dU σ 0 0 = (σ.2-e.τ.2)-e.b*(σ.1-e.τ.1)+e.first.l*(σ.1-e.τ.1)^2/2 := by
  simp only [dU,add_zero,← e.height]
  unfold b Jet.B Jet.db Jet.ordinate
  ring

theorem dY_mid :
    e.dY σ 0 0 = -e.a*(σ.1-e.τ.1)+e.first.m*(σ.1-e.τ.1)^2/2 := by
  simp only [dY,add_zero,← e.base]
  unfold a Jet.A Jet.da Jet.longitude
  ring

end Chord

namespace Segment
variable {h : ℝ} (e : Segment h)

theorem glue_left (σ : Vec) :
    e.chord.glue σ (-(e.w*e.r/2)) (-(e.w*e.s/2)) = e.primitive σ e.left := by
  obtain ⟨_,b,_,d⟩ := e.ends
  have eq : e.y₁-e.w*e.s/2 = e.left.2-e.j.z := by
    unfold y₁
    unfold v at d
    linarith only [d]
  simp only [Chord.glue,chord,← sub_eq_add_neg,b,d,eq]
  rfl

end Segment
end Thomson.Competitor.Cylinder
