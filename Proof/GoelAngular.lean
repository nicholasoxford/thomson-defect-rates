module

public import GeoWeakTests
public import GoelInverse
public import GeoForms

@[expose] public section

-- GoelWeak
/-! The weak field uses estimates for finite harmonic tests only. -/
noncomputable section
namespace Thomson.Email

theorem rates_from_weak (A : AtomicProfile)
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.WeakField) : SimultaneousRates ∧ Schedule :=
  rates_from_profile A cell charts field.field

end Thomson.Email

end

-- GoelLocal
/-! A local formulation of the geometric part of the proposed rates. -/
noncomputable section
namespace Thomson
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology StrainProduct
attribute [local instance] Spherical.sphMeas Spherical.sphBor

namespace DyadicGeo

def LocalInput : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ H B L w τ : ℝ,
    1 ≤ H ∧ 1 ≤ B ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, radius (L*h n) j < 2*w →
        ∃ F : LocalFields, F.Control x t (L*h n) j B ∧
          ∀ z, Free x t H (angle M H) z → ∃ k : ℤ,
            |CapLip.average (angle M H) (F.curvature j) z| =
              |(k:ℝ)*(π/3)-2*π*cos (angle M H)|

theorem LocalInput.field (fields : LocalInput) : WeakField := by
  intro M hm
  obtain ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,ev⟩ := fields M hm
  obtain ⟨ha,hs⟩ := angle_range hm hh
  refine ⟨H,B,L,w,τ,hh,hb,hl,hw,ht,?_⟩
  filter_upwards [ev] with n data
  intro x t hp top few j range
  obtain ⟨F,control,period⟩ := data x t hp top few j range
  have cg : Continuous (F.curvature j) := negDiv_cont control.form_c1
  exact ⟨F.curvature j,cg.measurable,integrable cg,period,
    control.weak Email.sphericalModes ha.le (hs.trans (by norm_num))⟩

end DyadicGeo

theorem Email.rates_from_local (A : Email.AtomicProfile)
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Email.Atlas cell)
    (field : DyadicGeo.LocalInput) : Email.SimultaneousRates ∧ Email.Schedule :=
  Email.rates_from_weak A cell charts field.field

end Thomson

end
