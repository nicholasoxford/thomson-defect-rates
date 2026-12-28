module

public import HankelTransfer
public import GoelCounts

@[expose] public section

/-!
# Proposed answer to the Coulomb case of Open Question 7.1
This is a reduction with six explicit inputs. In particular no part of
this file constructs the self-dual deficit, the planar cell limit,
the surface atlas or the quantized field.
-/
noncomputable section
namespace Thomson.Email
open Filter Topology Real

/-- Include a monotone tolerance schedule for the manuscript's cyclic
counts. The simultaneous test is handled by SimultaneousRates. -/
def Schedule : Prop :=
  ∀ b : ℕ → ℝ, Tendsto (fun n => b n / √(n:ℝ)) atTop atTop →
    ∃ η : ℕ → ℝ, Shrinks η ∧ Antitone η ∧
      (∀ᶠ n in atTop, ∀ x : Ground n,
        (max (K n x (η n)) (geodesicCount n x (η n)) : ℝ) ≤ b n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Ground n,
        (max (K n x (η n)) (geodesicCount n x (η n)) : ℝ) / n < ε

theorem email (p : Plane Triangle.constant) (decay : TailDecay p.Φ)
    (abel : ∀ᶠ n in atTop, Nonempty (AbelData (compact p.Φ n) n))
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : SimultaneousRates ∧ Schedule := by
  obtain ⟨P,_,ker⟩ := p.spherical decay abel
  obtain ⟨_,_,cmp⟩ := comparison sphericalModes P ker cell charts
  exact ⟨simultaneous P ker cell charts field,
    fun _ => common_budget (DyadicGeo.geometry_of_field field) cmp.budget⟩

end Thomson.Email
