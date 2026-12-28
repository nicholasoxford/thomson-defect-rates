module

public import GeoVelocity
public import GeoBoundary

@[expose] public section

/-!
# Rotation charts with sixth-turn transitions

There is no global choice of argument or frame in the hypotheses.
We choose one local representative at each parameter and prove that
their sixth powers agree locally and across the endpoints.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real Filter Topology RoundCenter Spherical

def Frames (V : AngularVector) (z : Center) (θ : ℝ) : Prop :=
  ∃ (σ : ℝ) (valid : Center → Set ℂ), |σ| = 1 ∧
    (∀ p a b, a ∈ valid p → b ∈ valid p → ∃ ξ : ℂ, ξ ^ 6 = 1 ∧ a = ξ*b) ∧
    ∀ s : ℝ, ∃ (v : ℝ → ℂ) (w : ℂ), HasDerivAt v w s ∧
      (∀ᶠ t in 𝓝 s, ‖v t‖ = 1 ∧ v t ∈ valid (latitude z (cos θ) t)) ∧
      (star (v s) * w).im = σ * boundarySpeed V z θ s + cos θ

theorem Frames.phase {V : AngularVector} {z : Center} {θ : ℝ}
    (F : Frames V z θ) : ChartPhase V z θ := by
  obtain ⟨σ,valid,sign,compatible,charts⟩ := F
  choose v w dv near speed using charts
  have uniq (p : Center) (a b : ℂ) (ha : a ∈ valid p) (hb : b ∈ valid p) : a^6 = b^6 := by
    obtain ⟨ξ,hξ,eq⟩ := compatible p a b ha hb
    rw [eq,mul_pow,hξ,one_mul]
  have value (t : ℝ) := (near t).self_of_nhds
  refine ⟨σ,fun t => (v t t)^6,sign,?_,?_,fun s => ⟨v s,?_,?_⟩⟩
  · apply pow_ne_zero
    intro h
    simpa [h] using (value 0).1
  · have e : latitude z (cos θ) (2*π) = latitude z (cos θ) 0 := by
      simpa only [zero_add] using latitude_periodic z (cos θ) 0
    apply uniq _ _ _ _ (value 0).2
    rw [← e]
    exact (value _).2
  · filter_upwards [near s] with t ht
    exact uniq _ _ _ (value t).2 ht.2
  · apply (dv s).congr_deriv
    exact (unit_velocity (dv s) ((near s).mono fun _ h => h.1)).trans (by rw [speed s])

end Thomson.DyadicGeo

