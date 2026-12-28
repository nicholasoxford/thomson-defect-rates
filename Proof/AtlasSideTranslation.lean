module

public import AtlasSidePlateau

@[expose] public section

/-!
# Exact translation law on a plateau of the regularized potential

Once the generating function agrees locally with a shifted cubic plus
a constant, the derivative identities identify the two triangular maps.
The shifted argument is required only to be on the original positive
branch. The unchanged map is evaluated in relative height coordinates.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Potential
open Planar Filter Topology

variable {R : ℝ} {P : Potential R} {j k : Jet} {x₁ x₂ κ : ℝ}
    {σ p z : Grid}

def ShiftedAt (P : Potential R) (j k : Jet) (x₁ x₂ : ℝ) (σ : Grid)
    (κ : ℝ) (p : Grid) : Prop :=
  P.H =ᶠ[𝓝 p] fun q =>
    j.shifted x₁ q.1 (q.2+k.z-j.z) σ - k.potential x₂ q.1 q.2 + κ

namespace ShiftedAt

theorem path (e : P.ShiftedAt j k x₁ x₂ σ κ p)
    {x y : ℝ → ℝ} {a b t : ℝ} (dx : HasDerivAt x a t) (dy : HasDerivAt y b t)
    (pt : (x t,y t) = p) :
    P.d (a,b) p =
      (j.ordinate (p.1-σ.1) (p.2+k.z-j.z) + σ.2 - k.ordinate p.1 p.2)*a +
      (j.longitude x₁ (p.1-σ.1) (p.2+k.z-j.z) - k.longitude x₂ p.1 p.2)*b := by
  subst p
  have first := (j.potential_deriv x₁ (dx.sub_const σ.1) ((dy.add_const k.z).sub_const j.z)).add
    (dx.const_mul σ.2)
  have second := k.potential_deriv x₂ dx dy
  have total := (first.sub second).add_const κ
  have agree : (fun u => P.H (x u,y u)) =ᶠ[𝓝 t] fun u =>
      j.shifted x₁ (x u) (y u+k.z-j.z) σ - k.potential x₂ (x u) (y u) + κ :=
    (dx.prodMk dy).continuousAt.eventually e
  have der := (P.der (dx.prodMk dy)).unique (total.congr_of_eventuallyEq agree)
  exact der.trans (by dsimp only; ring)

theorem gradients (e : P.ShiftedAt j k x₁ x₂ σ κ p) :
    P.correction.X p.1 p.2 =
      j.longitude x₁ (p.1-σ.1) (p.2+k.z-j.z) - k.longitude x₂ p.1 p.2 ∧
    P.correction.V p.1 p.2 =
      j.ordinate (p.1-σ.1) (p.2+k.z-j.z) + σ.2 - k.ordinate p.1 p.2 := by
  have x := e.path (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2) rfl
  have y := e.path (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2) rfl
  simp only [mul_zero,mul_one,zero_add,add_zero] at x y
  exact ⟨x,y⟩

theorem forward (e : P.ShiftedAt j k x₁ x₂ σ κ p) (hj : j.Range) (hk : k.Range)
    (hs : R ≤ 1/10000) (inside : p ∈ (P.patch x₂ hk hs).Q)
    (grid : (P.patch x₂ hk hs).grid p = z)
    (small : |p.1-σ.1| ≤ 1/10000) (height : |z.2-j.z| ≤ 1/10000) :
    (P.patch x₂ hk hs).forward z = j.forward x₁ (z.1,z.2-j.z) + σ := by
  have X : k.longitude x₂ p.1 p.2+P.correction.X p.1 p.2=z.1 := congrArg Prod.fst grid
  have Y : p.2+k.z=z.2 := congrArg Prod.snd grid
  rw [e.gradients.1,Y,add_sub_cancel] at X
  have solve := hj.uniqueU small height X
  have left : (P.patch x₂ hk hs).forward z = (P.patch x₂ hk hs).label p :=
    (congrArg (P.patch x₂ hk hs).forward grid.symm).trans
      ((P.patch x₂ hk hs).forward_grid inside)
  rw [left]
  change (p.1,k.ordinate p.1 p.2+P.correction.V p.1 p.2) = _
  rw [e.gradients.2,Y,add_sub_cancel]
  apply Prod.ext <;> simp [Jet.forward,solve]

end ShiftedAt
end Thomson.Competitor.Cylinder.Potential

