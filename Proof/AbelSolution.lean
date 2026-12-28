module

public import AbelCompact
public import AbelPole
public import AbelLift
public import AbelIdentity

@[expose] public section

/-! The inverse required by the spherical transfer exists for every admissible
compact radial profile, with its positive lower comparison and continuous
chordal remainder. This construction is independent of any interpolation formula.
-/
noncomputable section
namespace Thomson.Email
open Real Filter Topology Set

theorem solve_projection {w : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (c : ContinuousOn w (Ioi 0)) (nn : ∀ r, 0 < r → 0 ≤ w r)
    (cut : ∀ y, 3/(2*h n) ≤ y → w y = 0)
    {v : ℝ} (pole : Tendsto (fun y => 1/y - w y) (𝓝[>] 0) (𝓝 v)) :
    Nonempty (InverseProjection w n) := by
  have hh := h_pos hn
  let L := 3/(2*h n)
  have hl : 0 < L := by unfold L; positivity
  have sm : (h n)^2*L^2 < 4 := by
    unfold L
    rw [← mul_pow,show h n*(3/(2*h n)) = 3/2 by field_simp]
    norm_num
  obtain ⟨_,lim⟩ := liftRad_pole hh hl sm c pole
  obtain ⟨f,cf,eq⟩ := chord_exists hh (liftRad_cont hh hl sm c cut) lim
  exact ⟨⟨liftRad (h n) L w,f,cf,eq,fun t ht _ => liftRad_lower hh sm nn t ht,
    liftRad_off hh hl sm cut,liftRad_projection hh hl sm c cut⟩⟩

theorem AtomicProfile.inverse (A : AtomicProfile) : A.Inverse := by
  obtain ⟨p,ep⟩ := A.plane.deficit
  have pos : ∀ᶠ n in atTop, ∀ r, 0 < r → 0 ≤ compact A.deficiency n r := by
    have hi := compact_nn p
    rw [ep] at hi
    exact hi
  filter_upwards [pos,sqrt_large,eventually_gt_atTop 0] with n nn large hn
  exact solve_projection hn (A.compact_cont n) nn (compact_cut large) (A.compact_limit large)

theorem from_profile (A : AtomicProfile)
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : Claims Triangle.constant :=
  from_projections A A.inverse cell charts field

end Thomson.Email

