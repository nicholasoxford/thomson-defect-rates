module

public import SphericalCrystallization.External.Triangular.Energy.Gaussian
public import AtomicImportedMargins
public import AtomicImportedEnvelope
public import GoelInterior
public import AtomicLower

@[expose] public section

/-! # The concrete triangular profile and its use on the round sphere -/
noncomputable section

/-! The origin value of the transformed Gaussian minorant minus the
direct minorant. All sums stay real, so no sign information is lost
when the origin is separated from the other lattice sites. -/
namespace Thomson.Email.Imported
open OAI.AtomicTriangular

private theorem gaussian_site (α : ℝ) (v : ℤ × ℤ) (hv : v ≠ 0) :
    gaussPot α (‖triangularPoint v‖^2) = Triangle.summand α v := by
  have nz : v ≠ (0,0) := hv
  have norm : b * ‖triangularPoint v‖^2 = Triangle.form v :=
    triangularPoint_norm_sq v.1 v.2
  have scale : (2 / Real.sqrt 3) * b = 1 := by
    rw [b, div_mul_div_cancel₀ (show Real.sqrt 3 ≠ 0 by positivity), div_self (show (2 : ℝ) ≠ 0 by norm_num)]
  have eq : (2 / Real.sqrt 3) * Triangle.form v = ‖triangularPoint v‖^2 := by
    rw [← norm, ← mul_assoc, scale, one_mul]
  rw [Triangle.summand, ite_eq_right nz, gaussPot,
    mul_assoc (-Real.pi * α) (2 / Real.sqrt 3) (Triangle.form v), eq]

private theorem pair_origin {α : ℝ} (ha : 0 < α) (p : GaussianPair α)
    (hp : GaussianLatticePoisson p) : p.second 0 - p.first 0 = Triangle.theta α := by
  have full : (∑' v : ℤ × ℤ, p.first (triangularPoint v)) = p.second 0 := by
    rw [hp.poisson, tsum_eq_single 0 (fun v hv => p.lattice_zeros v hv), triangularPoint_zero]
  have rem : (∑' v : ℤ × ℤ, (p.first (triangularPoint v) - Triangle.summand α v)) =
      p.first (triangularPoint 0) - Triangle.summand α 0 := by
    apply tsum_eq_single 0
    intro v hv
    exact sub_eq_zero.mpr ((p.lattice_contact v hv).trans (gaussian_site α v hv))
  have origin : Triangle.summand α 0 = 0 := by
    rw [Triangle.summand, ite_eq_left (show (0 : ℤ × ℤ) = (0,0) from rfl)]
  rw [hp.first_summable.tsum_sub (Triangle.summable ha), full, ← Triangle.theta_eq,
    triangularPoint_zero, origin, sub_zero] at rem
  linarith only [rem]

/-- The large-parameter pair consists of the normalized interpolants on
sides zero and one. The local theta series omits the zero vector. -/
theorem large_origin {α : ℝ} (hα : 1 ≤ α) :
    (largeGaussianPair hα).second 0 - (largeGaussianPair hα).first 0 = Triangle.theta α :=
  pair_origin (zero_lt_one.trans_le hα) (largeGaussianPair hα) (largeGaussianPair_poisson hα)

end Thomson.Email.Imported

/-!
# The normalized triangular interpolants

Extend the parameter to all real inputs by fixing it at one below the
integration range. The profile uses the actual two Schwartz functions.
The second function retains its certified lower bounds in the normalized
squared-radius coordinate.
-/
namespace Thomson.Email.Imported
open OAI.AtomicTriangular OAI.AtomicTriangular.Construction

def alpha (u : ℝ) := (max 1 u)^2

theorem alpha_ge (u : ℝ) : 1 ≤ alpha u :=
  one_le_pow₀ (le_max_left 1 u)

theorem alpha_eq {u : ℝ} (hu : 1 ≤ u) : alpha u = u^2 := by
  rw [alpha, max_eq_right hu]

def pair (u : ℝ) : GaussianPair (alpha u) :=
  largeGaussianPair (alpha_ge u)

def first (u : ℝ) : XY → ℝ := (pair u).first
def second (u : ℝ) : XY → ℝ := (pair u).second

theorem swap (u : ℝ) : SwapPair (first u) (second u) :=
  ⟨(pair u).first.integrable, (pair u).second.integrable,
   (pair u).first_radial, (pair u).second_radial,
   (pair u).fourier_first, (pair u).fourier_second⟩

private theorem second_margin (u r : ℝ) :
    ∃ J : ℝ, second u (radialPoint r) =
        waveAmp (Q 1) (alpha u) (radialSquared r) * J ∧
      MarginAt 1 (radialSquared r) J := by
  have hz := gaussianZ_bounds (alpha_ge u)
  refine ⟨actualJ 1 (gaussianZ (alpha u)) hz.1 hz.2.le (radialSquared r), ?_, ?_⟩
  · have eq : radial (radialPoint r) = radialSquared r := rescale_radial r
    change actualSchwartz 1 (gaussianZ (alpha u)) hz.1 hz.2.le (radialPoint r) = _
    rw [actualSchwartz_apply, eq]
    exact (div_mul_eq_mul_div₀ _ _ _).symm
  · have nn : 0 ≤ radialSquared r := sq_nonneg _
    simpa only [MarginAt, one_mul] using interpolation_margins hz.1 hz.2.le nn

theorem actual : Interpolant first second (Q 1) where
  q_pos := Q_one_pos
  pair u _ := swap u
  origin u hu := (large_origin (alpha_ge u)).trans (congrArg Triangle.theta (alpha_eq hu.le))
  minor u hu x := by
    rw [← alpha_eq hu.le]
    exact (pair u).minorant x
  positive u _ x := (pair u).positive x
  margin u hu r := by
    rw [← alpha_eq hu.1.le]
    exact second_margin u r

end Thomson.Email.Imported

/-! Assemble the large-parameter minorants at the prescribed scale. -/
namespace Thomson.Email.Imported
open OAI.AtomicTriangular.Construction

theorem first_eq : first = scaledMember 0 1 := by
  funext u x
  change actualSchwartz 0 (gaussianZ ((max 1 u)^2)) (gaussianZ_clamp_bounds u).1
    (gaussianZ_clamp_bounds u).2.le x = _
  rw [actualSchwartz,smul_apply,smul_eq_mul]
  rfl

theorem second_eq : second = scaledMember 1 0 := by
  funext u x
  change actualSchwartz 1 (gaussianZ ((max 1 u)^2)) (gaussianZ_clamp_bounds u).1
    (gaussianZ_clamp_bounds u).2.le x = _
  rw [actualSchwartz,smul_apply,smul_eq_mul]
  rfl

theorem envelope :
    RayEnvelope (profiled first second) spectralDifference (Q 1) := by
  rw [first_eq,second_eq]
  exact large_envelope

def profile : AtomicProfile := actual.assembled envelope

open Filter Topology Real

theorem lower :
    ∀ᶠ n : ℕ in atTop, ∀ x : Config n, Feasible x →
      (n:ℝ)^2 - Triangle.constant * n * √(n:ℝ) - √(n:ℝ)/1000000 ≤ energy x :=
  profile.lower

theorem penalty :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ x, Trade.cost n x ≤
      D*(1+h n*Trade.remainder Triangle.constant n x) :=
  profile.penalty

theorem rates (charts : Atlas Competitor.Planar.concrete)
    (field : DyadicGeo.CollarInput) : SimultaneousRates ∧ Schedule :=
  rates_from_planar profile charts field

end Thomson.Email.Imported

namespace Thomson.Email.Imported

theorem rates_cuts (charts : Competitor.CutCharts)
    (fields : DyadicGeo.CollarInput) : SimultaneousRates ∧ Schedule :=
  rates_from_cuts profile charts fields

theorem rates_maps (charts : Competitor.TiledCharts)
    (fields : DyadicGeo.MapInput) : SimultaneousRates ∧ Schedule :=
  rates_from_maps profile charts fields

theorem rates_local (charts : Atlas Competitor.Planar.concrete)
    (fields : DyadicGeo.LocalInput) : SimultaneousRates ∧ Schedule :=
  rates_from_local profile Competitor.Planar.concrete charts fields

end Thomson.Email.Imported

#print axioms OAI.AtomicTriangular.Construction.interpolation_margins
#print axioms Thomson.Email.Imported.large_origin
#print axioms Thomson.Email.Imported.lower
#print axioms Thomson.Email.Imported.penalty
#print axioms Thomson.Email.Imported.actual
#print axioms Thomson.Email.Imported.envelope
#print axioms Thomson.Email.Imported.profile
#print axioms Thomson.Email.Imported.rates
#print axioms Thomson.Email.Imported.rates_cuts
#print axioms Thomson.Email.Imported.rates_maps
#print axioms Thomson.Email.Imported.rates_local
#check Thomson.Email.Imported.profile
#check Thomson.Email.Imported.rates
#check Thomson.Email.Imported.rates_local

#check Thomson.Email.Imported.lower
#check Thomson.Email.Imported.penalty
