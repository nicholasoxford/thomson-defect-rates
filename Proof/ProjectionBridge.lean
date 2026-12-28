module

public import ProjectionTransfer
public import AtomicAssembly

@[expose] public section

/-!
# What remains of the inverse Abel step
The projection on the two-dimensional radial variable is the only
integral equation here. No Legendre coefficients are supplied.
-/
noncomputable section
namespace Thomson.Email
open Real Set Topology Filter MeasureTheory

theorem compact_finite {Φ : ℝ → ℝ} (fin : massFinite Φ) (n : ℕ) :
    massFinite (compact Φ n) := by
  have m : IntegrableOn (fun r => fee n*(r*Qspace r)) (Ioi 0) :=
    Integrable.const_mul Qspace_mass (fee n)
  have eq (r : ℝ) : r * compact Φ n r =
      r * Φ r - r * tail Φ n r - fee n*(r*Qspace r) := by
    unfold compact
    ring
  unfold massFinite
  simp_rw [eq]
  exact Integrable.sub (Integrable.sub fin (tail_mass fin n)) m

theorem compact_support {Φ : ℝ → ℝ} {n : ℕ} (large : 6.4 ≤ √(n:ℝ)) (r : ℝ)
    (hr : π/h n ≤ r) : compact Φ n r = 0 := by
  apply compact_off large
  apply le_trans _ hr
  rw [h,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right pi_gt_three.le (sqrt_nonneg (n:ℝ)),large]

structure InverseProjection (w : ℝ → ℝ) (n : ℕ) where
  W : ℝ → ℝ
  f : ℝ → ℝ
  cont : ContinuousOn f (Icc (-1) 1)
  chord : ∀ d : ℝ, 0 < d → d ≤ 2 → f (1-d^2/2) = d⁻¹ - W (d/h n)/h n
  lower : ∀ t : ℝ, 0 < t → t ≤ 2/h n → w (psi (h n) t) ≤ W t
  off : ∀ y : ℝ, 3/(2*h n) ≤ y → W y = 0
  abel : ∀ u ∈ Ioo (0:ℝ) (π/h n),
    projection (3/(2*h n)) W (xi (h n) u) = projection (π/h n) w u

def InverseProjection.data {w : ℝ → ℝ} {n : ℕ} (p : InverseProjection w n)
    (hn : 0 < n) (fm : massFinite w) (cut : ∀ r, π/h n ≤ r → w r = 0) :
    AbelData w n where
  W := p.W
  f := p.f
  cont := p.cont
  chord := p.chord
  lower := p.lower
  off y hy := p.off y (by
    refine le_trans ?_ hy.le
    have hp := h_pos hn
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith)
  moment := from_projection (h_pos hn) p.cont p.chord p.off fm cut p.abel

def AtomicProfile.Inverse (A : AtomicProfile) : Prop :=
  ∀ᶠ n in atTop, Nonempty (InverseProjection (compact A.deficiency n) n)

theorem AtomicProfile.abelData (A : AtomicProfile) (inv : A.Inverse) :
    ∀ᶠ n in atTop, Nonempty (AbelData (compact A.deficiency n) n) := by
  filter_upwards [inv,eventually_gt_atTop 0,sqrt_large] with n proj hn large
  obtain ⟨p⟩ := proj
  exact ⟨p.data hn (compact_finite A.plane.finite n) (compact_support large)⟩

theorem from_projections (A : AtomicProfile) (inv : A.Inverse)
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : Claims Triangle.constant :=
  from_plane A.plane A.tail_decay (A.abelData inv) cell charts field

end Thomson.Email
