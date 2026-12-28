module

public import GeoConnection

@[expose] public section

/-! # Column derivatives in a latitude frame -/
noncomputable section
namespace Thomson.DyadicGeo
open Real RoundCenter Spherical Filter Topology

/-- The velocity of the frame contributes cos θ. The ordinary derivative
of each column includes this frame motion and the covariant Hessian term. -/
def LatitudeCharts (F : Stretch) (j : ℕ) (z : Center) (θ : ℝ) : Prop :=
  ∃ valid : Center → Set (ℂ × ℂ),
    (∀ p a b c d, (a,b) ∈ valid p → (c,d) ∈ valid p →
      ∃ ξ : ℂ, ξ^6 = 1 ∧ a = ξ*c ∧ b = ξ*d) ∧
    ∀ t : ℝ, ∃ (a b : ℝ → ℂ) (u : PolarJet) (f : Axes),
      a t = u.a ∧ b t = u.b ∧
      (∀ᶠ r in 𝓝 t, (a r,b r) ∈ valid (latitude z (cos θ) r)) ∧
      HasDerivAt a ((sin θ : ℂ)*u.ay + (cos θ : ℂ)*u.b) t ∧
      HasDerivAt b ((sin θ : ℂ)*u.byy - (cos θ : ℂ)*u.a) t ∧
      F.Fits j (latitude z (cos θ) t) f u ∧
      ∀ i, rotD i (height z) (latitude z (cos θ) t) = -(sin θ)*f.y i

theorem LatitudeCharts.developed {F : Stretch} {j : ℕ} {z : Center} {θ : ℝ}
    (h : LatitudeCharts F j z θ) : Developed ((F.fields j).form j) z θ := by
  obtain ⟨valid,overlap,charts⟩ := h
  refine ⟨-1,valid,by norm_num,overlap,fun t => ?_⟩
  obtain ⟨a,b,u,f,ea,eb,mem,da,db,fit,dir⟩ := charts t
  refine ⟨a,b,_,_,da,db,by rw [ea,eb]; exact u.pos,mem,?_⟩
  rw [ea,eb,fit.boundary dir,neg_one_mul,neg_neg]
  exact u.dphase (sin θ) (cos θ)

end Thomson.DyadicGeo

