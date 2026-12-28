module

public import GeoAxis
public import GeoTorsion
public import GeoStress

@[expose] public section

/-!
# The connection obtained from a sum of localized stretch tensors

The product of stretch and angular velocity cancels the cofactor term
in the two-dimensional torsion equation. The summed derivatives are
computed with respect to the moving projected rotation axes.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real Spherical RoundCenter

namespace PolarJet

def omega (u : PolarJet) (f : Axes) (a : Fin 3) := u.xangle*f.x a + u.yangle*f.y a

def tensor (u : PolarJet) (f : Axes) (ab : Fin 3 × Fin 3) :=
  f.eval u.s11 u.s12 u.s22 ab.1 ab.2

def change (u : PolarJet) (f : Axes) (a b : Fin 3) :=
  f.change u.s11 u.s12 u.s22 u.ax'.re u.bx'.re u.bx'.im
    u.ay'.re u.ay'.im u.byy'.im a b

theorem connection (u : PolarJet) (f : Axes) (a : Fin 3) :
    (∑ b, u.change f a b) + interaction (u.tensor f) (u.omega f) a = u.omega f a := by
  simp only [change,interaction,tensor,omega]
  rw [f.divergence,f.contraction,u.curl_re,u.curl_im]
  ring

end PolarJet

theorem interaction_zero (v : Fin 3 → ℝ) (a : Fin 3) : interaction 0 v a = 0 := by
  simp [interaction]

theorem interaction_additive {s : Finset ℕ} (M : ℕ → Fin 3 × Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (a : Fin 3) :
    ∑ i ∈ s, interaction (M i) v a = interaction (fun b => ∑ i ∈ s, M i b) v a := by
  simp only [interaction,Finset.sum_sub_distrib,Finset.sum_mul]
  exact congrArg₂ (· - ·) Finset.sum_comm Finset.sum_comm

theorem interaction_scale (M : Fin 3 × Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) (a : Fin 3) :
    interaction (fun b => c*M b) v a = c*interaction M v a := by
  simp only [interaction,mul_assoc,← Finset.mul_sum,mul_sub]

namespace Stretch

structure Fits (F : Stretch) (j : ℕ) (p : Center) (f : Axes) (u : PolarJet) : Prop where
  value : ∀ a, ∑ i ∈ Finset.range (j+1), F.matrix i a p = -(4*π) * u.tensor f a
  derivative : ∀ a b, ∑ i ∈ Finset.range (j+1), rotD b (F.matrix i (a,b)) p =
    -(4*π) * u.change f a b
  active : ∀ i ≤ j, F.atPoint i p ≠ 0 → F.spinAt i p = u.omega f

variable {F : Stretch} {j : ℕ} {p : Center} {f : Axes} {u : PolarJet}

theorem Fits.error (h : F.Fits j p f u) (a : Fin 3) :
    (F.fields j).err a p = 4*π * interaction (u.tensor f) (u.omega f) a := by
  have same (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
      interaction (F.atPoint i p) (F.spinAt i p) a =
        interaction (F.atPoint i p) (u.omega f) a := by
    by_cases off : F.atPoint i p = 0
    · simp only [off,interaction_zero]
    · rw [h.active i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) off]
  change -(∑ i ∈ Finset.range (j+1), interaction (F.atPoint i p) (F.spinAt i p) a) = _
  rw [Finset.sum_congr rfl same,interaction_additive (fun i => F.atPoint i p)]
  simp only [atPoint,h.value]
  rw [interaction_scale,neg_mul,neg_neg]


theorem Fits.form (h : F.Fits j p f u) (a : Fin 3) :
    (F.fields j).form j a p = 4*π * u.omega f a := by
  rw [LocalFields.form,h.error,← u.connection f a]
  simp only [LocalFields.line,fields,driver,negDiv,add_zero,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [h.derivative,← Finset.mul_sum]
  ring

theorem Fits.boundary {z : Center} {θ t s : ℝ}
    (h : F.Fits j (latitude z (cos θ) t) f u)
    (direction : ∀ a, rotD a (height z) (latitude z (cos θ) t) = -s*f.y a) :
    boundarySpeed ((F.fields j).form j) z θ t = -(s*u.yangle) := by
  have hxy : ∑ a, u.omega f a * f.y a = u.yangle := by
    simp only [PolarJet.omega,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      ← sq,f.xy,f.yy,mul_zero,mul_one,zero_add]
  rw [boundarySpeed,heightFlux,div_eq_iff (by positivity : 4*π ≠ 0)]
  simp only [h.form,direction]
  calc
    _ = (4*π * -s) * ∑ a, u.omega f a * f.y a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by rw [hxy]; ring

end Stretch
end Thomson.DyadicGeo

