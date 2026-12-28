module

public import GeoCharts
public import GeoPolar

@[expose] public section

/-! # The rotational part of an oriented local differential -/
noncomputable section
namespace Thomson.DyadicGeo
open Real Filter Topology RoundCenter Spherical

/-- Twice the complex linear part of the differential with columns a,b. -/
def linearPart (a b : ℂ) : ℂ := a - Complex.I * b

theorem linearPart_ne {a b : ℂ} (h : 0 < (star a * b).im) : linearPart a b ≠ 0 := by
  intro eq
  have e : a = Complex.I * b := sub_eq_zero.mp eq
  rw [e,Complex.star_def,map_mul,Complex.conj_I,mul_assoc,Complex.conj_mul'] at h
  simp [sq,Complex.mul_re] at h
  nlinarith [sq_nonneg ‖b‖]

theorem spin_polar {z : ℂ} (h : ‖z‖ = 1) (v : ℝ) :
    (star z * (Complex.I * (v:ℂ) * z)).im = v := by
  rw [Complex.star_def,mul_comm (Complex.I * _),← mul_assoc,Complex.conj_mul',h]
  simp

/-- The columns are the images of the latitude's orthonormal frame.
Both columns change by the same sixth-turn rotation. Their lengths and
relative angle may change freely within an oriented chart. -/
def Developed (V : AngularVector) (z : Center) (θ : ℝ) : Prop :=
  ∃ (σ : ℝ) (valid : Center → Set (ℂ × ℂ)), |σ| = 1 ∧
    (∀ p a b c d, (a,b) ∈ valid p → (c,d) ∈ valid p →
      ∃ ξ : ℂ, ξ^6 = 1 ∧ a = ξ*c ∧ b = ξ*d) ∧
    ∀ s : ℝ, ∃ (a b : ℝ → ℂ) (A B : ℂ),
      HasDerivAt a A s ∧ HasDerivAt b B s ∧ 0 < (star (a s) * b s).im ∧
      (∀ᶠ t in 𝓝 s, (a t,b t) ∈ valid (latitude z (cos θ) t)) ∧
      (linearPart A B / linearPart (a s) (b s)).im =
        σ * boundarySpeed V z θ s + cos θ

theorem Developed.frames {V : AngularVector} {z : Center} {θ : ℝ}
    (h : Developed V z θ) : Frames V z θ := by
  obtain ⟨σ,valid,sign,change,localData⟩ := h
  refine ⟨σ,fun p => {r | ∃ a b, (a,b) ∈ valid p ∧ r = polarUnit (linearPart a b)},sign,?_,?_⟩
  · rintro p _ _ ⟨a,b,ab,rfl⟩ ⟨c,d,cd,rfl⟩
    obtain ⟨ξ,one,rfl,rfl⟩ := change p a b c d ab cd
    refine ⟨ξ,one,?_⟩
    rw [show linearPart (ξ*c) (ξ*d) = ξ * linearPart c d by unfold linearPart; ring,
      polarUnit_sixth one]
  · intro s
    obtain ⟨a,b,A,B,da,db,pos,mem,rate⟩ := localData s
    have df : HasDerivAt (fun t => linearPart (a t) (b t)) (linearPart A B) s :=
      da.sub (db.const_mul Complex.I)
    have nz := linearPart_ne pos
    refine ⟨_,_,polarUnit_deriv df nz,?_,?_⟩
    · filter_upwards [polarUnit_near df nz,mem] with t norm ht
      exact ⟨norm,a t,b t,ht,rfl⟩
    · exact (spin_polar (polarUnit_norm nz) _).trans rate

end Thomson.DyadicGeo

