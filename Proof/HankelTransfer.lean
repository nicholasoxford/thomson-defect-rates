module

public import HankelCutoff
public import CompactHankel
public import EmailProof

@[expose] public section

/-!
# From the concrete corrected plane to the spherical kernel
The existence of the Abel inverse with its moment identity is still an
input. The compact correction, compatible transform bounds and loss in
the diagonal are derived rather than postulated.
-/
noncomputable section
namespace Thomson.Email
open Real Set Filter Topology AnalyticEnergy

variable {C : ℝ} {Φ : ℝ → ℝ} {n : ℕ}

theorem TailDecay.le_transform (decay : TailDecay Φ) (fin : massFinite Φ) :
    ∀ᶠ n in atTop, ∀ s : ℝ, 0 < s → hankel (compact Φ n) s ≤ hankel Φ s := by
  filter_upwards [decay.small] with n bd
  intro s hs
  have le := (bd s hs).trans (mul_le_mul_of_nonneg_left (correction_lower s) (fee_nonneg n))
  unfold compact
  rw [hankel_sub fin (tail_mass fin n) Qspace_mass]
  linarith only [(abs_le.mp le).1]

/-- Inverse Abel transform on the chord interval, extended by zero.
The equality of moments is needed only at the Legendre frequencies. -/
structure AbelData (w : ℝ → ℝ) (n : ℕ) where
  W : ℝ → ℝ
  f : ℝ → ℝ
  cont : ContinuousOn f (Icc (-1) 1)
  chord : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1-d^2/2) = d⁻¹ - W (d/h n)/h n
  lower : ∀ t : ℝ, 0 < t → t ≤ 2/h n → w (2*arcsin (h n*t/2)/h n) ≤ W t
  off : ∀ t : ℝ, 2/h n < t → W t = 0
  moment : ∀ j, transferredMoment (h n) W j = hankel w (((j:ℝ)+1/2)*h n)

theorem AbelData.nonneg {w : ℝ → ℝ} (a : AbelData w n) (hn : 0 < n)
    (nn : ∀ r : ℝ, 0 < r → 0 ≤ w r) (t : ℝ) (ht : 0 < t) : 0 ≤ a.W t := by
  have hp := h_pos hn
  rcases le_or_gt t (2/h n) with le|gt
  · have top := (le_div_iff₀ hp).mp le
    have bound := (arc_cubic_scalar (mul_pos hp ht) (by rwa [mul_comm])).1
    exact (nn _ (div_pos ((mul_pos hp ht).trans_le bound) hp)).trans (a.lower t ht le)
  · exact (a.off _ gt).symm.le

theorem AbelData.near (a : AbelData (compact Φ n) n) (hn : 0 < n)
    (small : h n ≤ 1/100) (large : 6.4 ≤ √(n:ℝ)) (t : ℝ) (ht : 0 < t) (le : t ≤ 6.3) :
    a.W t ≥ Φ (2*arcsin (h n*t/2)/h n) -
        (if 2*arcsin (h n*t/2)/h n ≤ √2 then (1/1000000)*(h n)^2 else 0) := by
  have hp := h_pos hn
  have top : t ≤ 2/h n := (le_div_iff₀ hp).mpr
    (by linarith only [mul_le_mul_of_nonneg_right le hp.le,small])
  exact (compact_near large _ (scaled_arc_bounds hp small ht le).2).trans (a.lower t ht top)

theorem Plane.spherical (p : Plane C) (decay : TailDecay p.Φ)
    (abel : ∀ᶠ n in atTop, Nonempty (AbelData (compact p.Φ n) n)) :
    ∃ P : Deficit C, P.Φ = p.Φ ∧ ∀ᶠ n in atTop, Nonempty (Transfer P n) := by
  obtain ⟨P,eq⟩ := p.deficit
  have nn := compact_nn P
  rw [eq] at nn
  refine ⟨P,eq,?_⟩
  filter_upwards [nn,decay.le_transform p.finite,abel,eventually_gt_atTop 0,
    sqrt_large,h_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    small_from_abel P] with n pos cmp data hn large small short
  obtain ⟨a⟩ := data
  refine ⟨⟨a.W,a.f,hankel (compact p.Φ n),a.cont,a.chord,a.nonneg hn pos,a.moment,?_,?_,
      diagonal_from_abel P hn a.cont a.chord (by rw [eq]; exact a.near hn small large),
      short a.W (by rw [eq]; exact a.near hn small large)⟩⟩
  · intro s hs
    rw [eq,← p.dual s hs]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (cmp s hs) hs.le) _
  · exact (cmp _ (half_pos (h_pos hn))).trans (p.maximal _)

theorem from_plane (p : Plane Triangle.constant) (decay : TailDecay p.Φ)
    (abel : ∀ᶠ n in atTop, Nonempty (AbelData (compact p.Φ n) n))
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : Claims Triangle.constant := by
  obtain ⟨P,_,ker⟩ := p.spherical decay abel
  exact conditional P ker cell charts field

end Thomson.Email
