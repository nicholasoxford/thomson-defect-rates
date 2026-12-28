module

public import GeoLayer
public import GeoLatitude
public import GeoFlux
public import GeoPhase

@[expose] public section

/-!
# Boundary integral of angular divergence

Pairing both sides with every continuous function of height gives the
identity at every latitude, including both endpoints. The factor 4π is
the area of the unit sphere, because round is probability area.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Real MeasureTheory Spherical RoundCenter Set Filter Topology
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem latitude_test (z : Center) {f : Center → ℝ} (cf : Continuous f)
    {g : ℝ → ℝ} (cg : Continuous g) :
    (∫ p, f p * g (height z p) ∂round) =
      ∫ h in (-1:ℝ)..1, ((1/2) * latitudeMean z f h) * g h := by
  have c : Continuous (fun p => f p * g (height z p)) := cf.mul (cg.comp (height_cont z))
  rw [latitude_integral z c,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro h hh
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hh
  simp only [latitudeMean,latitude_height z hh,intervalIntegral.integral_mul_const]
  ring

variable {V : AngularVector}

theorem slice_flux (z : Center) (cv : ∀ a, SpinC1 (V a)) {c : ℝ}
    (hc : c ∈ Icc (-1:ℝ) 1) :
    sliceMass z (negDiv V) c = (1/2) * latitudeMean z (heightFlux z V) c := by
  refine continuous_pair_unique (sliceMass_cont z (negDiv_cont cv))
    (continuous_const.mul (latitudeMean_cont z (flux_cont z cv))) ?_ hc
  intro g cg
  simp only [Pi.mul_apply]
  rw [← layer_pair z (negDiv_cont cv) cg,← latitude_test z (flux_cont z cv) cg]
  exact flux_test z cv cg

def boundarySpeed (V : AngularVector) (z : Center) (θ : ℝ) (s : ℝ) :=
  heightFlux z V (latitude z (cos θ) s) / (4*π)

theorem speed_cont (cv : ∀ a, SpinC1 (V a)) (z : Center) (θ : ℝ) :
    Continuous (boundarySpeed V z θ) :=
  ((flux_cont z cv).comp ((latitude_cont z).comp
    ((continuous_const (y := cos θ)).prodMk continuous_id'))).div_const _

theorem cap_flux (cv : ∀ a, SpinC1 (V a)) (z : Center) (θ : ℝ) :
    CapLip.average θ (negDiv V) z = ∫ s in (0:ℝ)..2*π, boundarySpeed V z θ s := by
  change sliceMass z (negDiv V) (cos θ) = _
  rw [slice_flux z cv ⟨neg_one_le_cos θ,cos_le_one θ⟩,latitudeMean]
  unfold boundarySpeed
  rw [intervalIntegral.integral_div]
  ring


/-- A sixth-power phase on one latitude, with either choice of orientation.
The local rotation itself need not be globally single valued. -/
def ChartPhase (V : AngularVector) (z : Center) (θ : ℝ) : Prop :=
  ∃ (σ : ℝ) (u : ℝ → ℂ), |σ| = 1 ∧ u 0 ≠ 0 ∧ u (2*π) = u 0 ∧
    ∀ s, ∃ v : ℝ → ℂ, u =ᶠ[𝓝 s] (fun t => v t ^ 6) ∧
      HasDerivAt v (Complex.I * ((σ * boundarySpeed V z θ s + cos θ : ℝ) : ℂ) * v s) s

theorem ChartPhase.period {z : Center} {θ : ℝ} (h : ChartPhase V z θ)
    (cv : ∀ a, SpinC1 (V a)) :
    ∃ k : ℤ, |CapLip.average θ (negDiv V) z| = |(k:ℝ)*(π/3)-2*π*cos θ| := by
  obtain ⟨σ,u,hs,nz,eq,charts⟩ := h
  have c : Continuous (fun s => σ * boundarySpeed V z θ s) :=
    continuous_const.mul (speed_cont cv z θ)
  obtain ⟨k,hk⟩ := local_phase_period (θ := θ) c nz eq charts
  refine ⟨k,?_⟩
  rw [← hk,intervalIntegral.integral_const_mul,abs_mul,hs,one_mul,cap_flux cv]

end Thomson.DyadicGeo

