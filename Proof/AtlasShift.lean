module

public import AtlasCubic
public import AtlasRounding

@[expose] public section

/-! # Lattice translations for a cubic generating function

The two components of the gradient change by an exact quadratic polynomial
in the shift. This controls the derivative along either edge orientation.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

namespace Jet

def shifted (j : Jet) (x₀ u y : ℝ) (τ : Vec) :=
  j.potential x₀ (u-τ.1) y+τ.2*u

def tangent (j : Jet) (x₀ u y r s : ℝ) (τ : Vec) :=
  r*(j.ordinate (u-τ.1) y+τ.2)+s*j.longitude x₀ (u-τ.1) y

theorem response (j : Jet) (x₀ u y r s : ℝ) (τ τ' : Vec) :
    j.tangent x₀ u y r s τ' = j.tangent x₀ u y r s τ +
      r*(τ'.2-τ.2) + (-(r*j.B (u-τ.1) y) - s*j.A (u-τ.1) y)*(τ'.1-τ.1)
         + ((r*j.l+s*j.m)/2)*(τ'.1-τ.1)^2 := by
  unfold tangent ordinate longitude B A db da
  ring

end Jet

def target (τ d : Vec) (k : ℝ) : Vec := (τ.1+k*d.1,τ.2+k*d.2)

variable {h M K r s t D : ℝ} {τ d : Vec} {i : Index}

private theorem shift_sq (hk : |K| ≤ M)
    (hd : |d.1| ≤ 1) (rnd : Rounded h (target τ d K) i) :
    |h * (node i).1 - τ.1| ≤ h+M := by
  rw [show h * (node i).1 - τ.1 = (h * (node i).1 - (target τ d K).1) + K*d.1 by
    unfold target; ring]
  refine (abs_add_le _ _).trans (add_le_add rnd.1 ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans hk

def price (r s t : ℝ) (τ : Vec) (h : ℝ) (i : Index) :=
  r*(h*(node i).2-τ.2) + s*(h*(node i).1-τ.1) + t*(h*(node i).1-τ.1)^2

theorem rounding_loss (hh : 0 < h) (hk : |K| ≤ M*h)
    (hd : |d.1| ≤ 1) (rnd : Rounded h (target τ d K) i)
    (hr : |r| ≤ 12) (hs : |s| ≤ 18) (ht : |t| ≤ 2000)
    (small : 2000*(1+M)^2*h ≤ 1) :
    |price r s t τ h i - K*(r*d.2+s*d.1)| ≤ 31*h := by
  have b := shift_sq hk hd rnd
  have est : |t*(h*(node i).1-τ.1)^2| ≤ h := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ 2000*(h+M*h)^2 := by gcongr
      _ = 2000*(1+M)^2*h*h := by ring
      _ ≤ h := mul_le_of_le_one_left hh.le small
  have eq : price r s t τ h i - K*(r*d.2+s*d.1) =
      (r*(h*(node i).2-(target τ d K).2) + s*(h*(node i).1-(target τ d K).1)) +
        t*(h*(node i).1-τ.1)^2 := by
    unfold price target
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  refine (add_le_add (abs_add_le _ _) est).trans ?_
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul hr rnd.2 (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hs rnd.1 (abs_nonneg _) (by norm_num)
  linarith only [h1,h2]


/-- A perturbation of either interval sign is still usable at every point
where the unrounded residual is bounded by D*h. -/
theorem usable {b : ℝ} (hh : 0 < h) (unshifted : |b| ≤ D*h)
    (choice : M = 6*(D+32)) (hm : 0 ≤ M)
    (hd : |d.1| ≤ 1) (gain : 1/6 ≤ r*d.2+s*d.1)
    (hr : |r| ≤ 12) (hs : |s| ≤ 18) (ht : |t| ≤ 2000)
    (small : 2000*(1+M)^2*h ≤ 1) :
    (∀ i, Rounded h (target τ d (M*h)) i → h ≤ b + price r s t τ h i) ∧
    (∀ i, Rounded h (target τ d (-(M*h))) i → b + price r s t τ h i ≤ -h) := by
  have pos := mul_nonneg hm hh.le
  have g := mul_le_mul_of_nonneg_left gain pos
  have eq : M*h*(1/6) = D*h+32*h := by rw [choice]; ring
  constructor
  · intro i rnd
    have e := rounding_loss hh (abs_of_nonneg pos).le hd rnd hr hs ht small
    linarith only [(abs_le.mp e).1,(abs_le.mp unshifted).1,g,eq]
  · intro i rnd
    have e := rounding_loss hh (show |-(M*h)| ≤ M*h by rw [abs_neg,abs_of_nonneg pos])
      hd rnd hr hs ht small
    linarith only [(abs_le.mp e).2,(abs_le.mp unshifted).2,g,eq]

theorem horizontal_gain {V : ℝ} (hp : 1/2 ≤ V) (hv : V ≤ 6) (s : ℝ) :
    1/6 ≤ V⁻¹*((0,1) : Vec).2+s*((0,1) : Vec).1 := by
  have h : 0 < V := by linarith
  simp only [mul_one,mul_zero,add_zero,one_div]
  exact inv_anti₀ h hv

theorem vertical_gain {V U U₀ r : ℝ} (hp : 1/2 ≤ V) (hr : |r| ≤ 12)
    (close : |U-U₀| ≤ 1/100) :
    1/6 ≤ r*((-1,-U₀) : Vec).2 + (-(r*U)-V)*((-1,-U₀) : Vec).1 := by
  have b : |r*(U-U₀)| ≤ 12*(1/100:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul hr close (abs_nonneg _) (by norm_num)
  change 1/6 ≤ r*(-U₀) + (-(r*U)-V)*(-1)
  linarith only [hp,(abs_le.mp b).1]

end Thomson.Competitor.Cylinder

