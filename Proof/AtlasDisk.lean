module

public import CompetitorRows
public import CapLip

@[expose] public section

/-!
# Chord disks in the dilated sphere

Clipping the cap height at −1 keeps the cap formula valid for radii
exceeding the diameter. The same bound therefore applies to every disk
in a finite cover without a restriction on the covering radius.
-/
noncomputable section
namespace Thomson.Competitor
open Real MeasureTheory Set RoundCenter
attribute [local instance] sphereMeas sphereBorel

def diskAt (n : ℕ) (r : ℝ) (p : Center) :=
  {z : Center | radius n * dist p.val z.val ≤ r}

theorem diskAt_mass {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (p : Center) :
    (area n).real (diskAt n r p) ≤ π*r^2 := by
  have hp := radius_pos hn
  let a := max (-1:ℝ) (1 - (r / radius n)^2 / 2)
  have lo : -1 ≤ a := le_max_left _ _
  have hi : a ≤ 1 :=
    max_le (by norm_num) (sub_le_self _ (by positivity))
  have sub : diskAt n r p ⊆ closedCap p.val a := by
    intro z hz
    change radius n * dist p.val z.val ≤ r at hz
    rw [mul_comm] at hz
    have bd := (sq_le_sq₀ dist_nonneg (div_nonneg hr hp.le)).mpr ((le_div_iff₀ hp).mpr hz)
    rw [CapLip.dist_sq] at bd
    change a ≤ inner ℝ p.val z.val
    exact max_le (Spherical.height_bounds p z).1 (by linarith only [bd])
  have mass : round.real (diskAt n r p) ≤ (r / radius n)^2 / 4 := by
    apply (measureReal_mono sub).trans
    rw [closed_mass p.property lo hi]
    have h : 1 - (r / radius n)^2 / 2 ≤ a := le_max_right _ _
    linarith only [h]
  have eq : (area n).real (diskAt n r p) = n * round.real (diskAt n r p) := by
    simp [measureReal_def, area]
  rw [eq]
  refine (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)).trans_eq ?_
  unfold radius scale
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt Real.pi_pos.le]
  field_simp
  norm_num

theorem cover_mass {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) {U : Set Center}
    {s : Finset Center} (h : U ⊆ ⋃ p ∈ s, diskAt n r p) :
    (area n).real U ≤ s.card * (π*r^2) := by
  let : IsFiniteMeasure (area n) := by constructor; simp [area]
  refine (measureReal_mono h (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (μ := area n) s (diskAt n r)).trans ?_)
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := s) (fun p _ => diskAt_mass hn hr p))

end Thomson.Competitor

