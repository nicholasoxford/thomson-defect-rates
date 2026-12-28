module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spin-frame contractions in three axes

The tangent components of the projected axes are Yᵢ = (xᵢ,yᵢ).
The angular directions are Xⱼ = (yⱼ,−xⱼ). Differentiation of the
projected axes contributes −zᵢ Xⱼ in direction Xⱼ. Both terms from
the moving axes drop out of the divergence after contraction.
-/
noncomputable section
namespace Thomson.DyadicGeo

structure Axes where
  x : Fin 3 → ℝ
  y : Fin 3 → ℝ
  z : Fin 3 → ℝ
  xx : ∑ i, (x i)^2 = 1
  yy : ∑ i, (y i)^2 = 1
  xy : ∑ i, x i * y i = 0
  xz : ∑ i, x i * z i = 0
  yz : ∑ i, y i * z i = 0

/-- The symmetric form with rows (a,b), (b,c) on two component pairs. -/
def Axes.form (a b c u v s t : ℝ) := a*u*s + b*(u*t + v*s) + c*v*t

def Axes.eval (f : Axes) (a b c : ℝ) (i j : Fin 3) :=
  form a b c (f.x i) (f.y i) (f.x j) (f.y j)

def Axes.change (f : Axes) (a b c ax bx cx ay byy cy : ℝ) (i j : Fin 3) :=
  f.y j * f.eval ax bx cx i j - f.x j * f.eval ay byy cy i j -
    f.z i * form a b c (f.y j) (-f.x j) (f.x j) (f.y j) -
    f.z j * form a b c (f.x i) (f.y i) (f.y j) (-f.x j)

namespace Axes

variable (f : Axes)

theorem quadratic {h : Fin 3 → ℝ} (A B C D E : ℝ)
    (eq : ∀ j, h j = A*(f.x j)^2 + B*(f.x j*f.y j) + C*(f.y j)^2 +
      D*(f.x j*f.z j) + E*(f.y j*f.z j)) : ∑ j, h j = A + C := by
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    f.xx, f.xy, f.yy, f.xz, f.yz, mul_zero, mul_one, add_zero]

theorem divergence (a b c ax bx cx ay byy cy : ℝ) (i : Fin 3) :
    ∑ j, f.change a b c ax bx cx ay byy cy i j =
      (bx-ay)*f.x i + (cx-byy)*f.y i := by
  refine (f.quadratic
    (f.z i*b - ay*f.x i - byy*f.y i)
    ((ax-byy)*f.x i + (bx-cy)*f.y i - f.z i*(a-c))
    (bx*f.x i + cx*f.y i - f.z i*b)
    (b*f.x i + c*f.y i) (-(a*f.x i + b*f.y i)) ?_).trans (by ring)
  intro j
  unfold Axes.change eval form
  ring

theorem trace (a b c : ℝ) : ∑ j, f.eval a b c j j = a+c := by
  apply f.quadratic a (2*b) c 0 0
  intro j
  unfold eval form
  ring

theorem mul_vec (a b c α β : ℝ) (i : Fin 3) :
    ∑ j, f.eval a b c i j * (α*f.x j + β*f.y j) =
      (a*α+b*β)*f.x i + (b*α+c*β)*f.y i := by
  refine (f.quadratic (α*(a*f.x i + b*f.y i))
    (β*(a*f.x i + b*f.y i) + α*(b*f.x i + c*f.y i))
    (β*(b*f.x i + c*f.y i)) 0 0 ?_).trans (by ring)
  intro j
  unfold eval form
  ring

theorem contraction (a b c α β : ℝ) (i : Fin 3) :
    (∑ j, f.eval a b c i j * (α*f.x j + β*f.y j)) -
      (∑ j, f.eval a b c j j) * (α*f.x i + β*f.y i) =
    (b*β-c*α)*f.x i + (b*α-a*β)*f.y i := by
  rw [f.mul_vec, f.trace]
  ring

end Axes
end Thomson.DyadicGeo
