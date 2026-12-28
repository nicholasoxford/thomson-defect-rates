module

public import RadialBounds
public import RadialPair

@[expose] public section

/-! Construct the atomic predicates from a normalized planar Fourier pair,
its real-space interpolation data and the two regularity estimates. -/
noncomputable section
namespace Thomson.Email
open MeasureTheory Real Set

def profiled (f g : ℝ → XY → ℝ) (u : ℝ) := scaledRay (f u) (g u)

def MarginAt (k v y : ℝ) :=
  (v ≤ 1 → k*0.032*(v-1)^2 ≤ y) ∧
  (1 ≤ v → v ≤ 2 → k*0.007*(v-1)^2 ≤ y) ∧
  (2 ≤ v → v ≤ 3 → k*0.00024*(v-3)^2 ≤ y)

structure Interpolant (f g : ℝ → XY → ℝ) (q : ℝ) : Prop where
  q_pos : 0 < q
  pair : ∀ u : ℝ, 1 < u → SwapPair (f u) (g u)
  origin : ∀ u : ℝ, 1 < u → g u 0 - f u 0 = Triangle.theta (u^2)
  minor : ∀ u : ℝ, 1 < u → ∀ x, f u x ≤ exp (-π*u^2*‖x‖^2)
  positive : ∀ u : ℝ, 1 < u → ∀ x, 0 ≤ g u x
  margin : ∀ u ∈ Ioc (1:ℝ) (√2), ∀ r : ℝ, ∃ J : ℝ,
    g u (radialPoint r) = waveAmp q (u^2) (radialSquared r) * J ∧
    MarginAt 1 (radialSquared r) J

theorem MarginAt.transfer {k v y a J : ℝ} (hk : 0 < k)
    (floor : v ≤ 3 → k ≤ a) (est : a*J ≤ y) (cert : MarginAt 1 v J) :
    MarginAt k v y := by
  have move (h : v ≤ 3) (c x : ℝ) (hc : 0 ≤ c) (lo : 1*c*x^2 ≤ J) :
      k*c*x^2 ≤ y := by
    have e := floor h
    rw [one_mul] at lo
    rw [mul_assoc]
    exact (mul_le_mul e lo (by positivity) (hk.le.trans e)).trans est
  refine ⟨fun l => move (by linarith only [l]) _ _ (by norm_num) (cert.1 l),
    fun l r => move (by linarith only [r]) _ _ (by norm_num) (cert.2.1 l r),
    fun l r => move r _ _ (by norm_num) (cert.2.2 l r)⟩

namespace Interpolant
variable {f g : ℝ → XY → ℝ} {q : ℝ} (I : Interpolant f g q)
include I

theorem scaled_margin :
    ∃ k : ℝ, 0 < k ∧ ∀ u ∈ Ioc (1:ℝ) (√2), ∀ r : ℝ,
      MarginAt k (radialSquared r) (perWave (profiled f g) u r) := by
  obtain ⟨k,hk,low⟩ := waveAmp_floor I.q_pos
  refine ⟨k,hk,?_⟩
  intro u hu r
  have square : u^2 ∈ Icc (1:ℝ) 2 := by
    refine ⟨one_le_pow₀ hu.1.le,?_⟩
    exact (pow_le_pow_left₀ (zero_lt_one.trans hu.1).le hu.2 2).trans
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).le
  obtain ⟨J,eq,b⟩ := I.margin u hu r
  have nn : 0 ≤ radialSquared r := sq_nonneg _
  have le : g u (radialPoint r) ≤ perWave (profiled f g) u r :=
    scaledRay_le (I.minor u hu.1)
  rw [eq] at le
  exact b.transfer hk (fun hi => low _ square _ ⟨nn,hi⟩) le

def profile (spatial : SpatialData (profiled f g))
    (analytic : HolomorphicData (profiled f g)) : AtomicProfile where
  D := profiled f g
  spatial := spatial
  complexData := analytic
  eigen u hu := (I.pair u hu).hankel_eigen
  zero u hu := (scaledRay_zero _ _).trans (I.origin u hu)
  positive u hu r _ := (I.positive u hu _).trans (scaledRay_le (I.minor u hu))
  margin := by
    obtain ⟨k,hk,b⟩ := I.scaled_margin
    exact ⟨k,hk,fun u hu r _ _ => b u hu r⟩

end Interpolant
end Thomson.Email

