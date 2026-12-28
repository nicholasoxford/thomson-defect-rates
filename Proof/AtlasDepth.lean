module

public import AtlasTubes

@[expose] public section

/-!
# A clipped distance from sites with offsets

The cap is itself a candidate, so the empty family gives a constant.
A strict sublevel below the cap always has a witness even when the
infimum is not attained.
-/
noncomputable section
namespace Thomson.Competitor
open Real Set
open scoped NNReal

def depthFrom (n : ℕ) (F : Set (Center × ℝ)) (z : Center) : ℝ :=
  sInf (insert (√(radius n)) ((fun a : Center × ℝ => a.2 + radius n * dist a.1 z) '' F))

variable {n j : ℕ} {F : Set (Center × ℝ)}

theorem le_depthFrom {z : Center} {b : ℝ} (cap : b ≤ √(radius n))
    (h : ∀ a ∈ F, b ≤ a.2 + radius n * dist a.1 z) :
    b ≤ depthFrom n F z := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨a,ha,rfl⟩)
  · exact cap
  · exact h a ha

private theorem depth_candidates (hn : 0 < n) (hf : ∀ a ∈ F, 0 ≤ a.2) (z : Center) :
    0 ∈ lowerBounds (insert (√(radius n)) ((fun a : Center × ℝ =>
      a.2 + radius n * dist a.1 z) '' F)) := by
  rintro _ (rfl | ⟨a,ha,rfl⟩)
  · exact sqrt_nonneg _
  · exact add_nonneg (hf a ha) (mul_nonneg (radius_pos hn).le dist_nonneg)

theorem depthFrom_nonneg (hn : 0 < n) (hf : ∀ a ∈ F, 0 ≤ a.2) (z : Center) :
    0 ≤ depthFrom n F z :=
  le_csInf (insert_nonempty _ _) (depth_candidates hn hf z)

theorem depthFrom_cap (hn : 0 < n) (hf : ∀ a ∈ F, 0 ≤ a.2) (z : Center) :
    depthFrom n F z ≤ √(radius n) :=
  csInf_le ⟨0,depth_candidates hn hf z⟩ (mem_insert _ _)

theorem depthFrom_le (hn : 0 < n) (hf : ∀ a ∈ F, 0 ≤ a.2)
    {a : Center × ℝ} (ha : a ∈ F) (z : Center) :
    depthFrom n F z ≤ a.2 + radius n * dist a.1 z :=
  csInf_le ⟨0,depth_candidates hn hf z⟩ (Or.inr ⟨a,ha,rfl⟩)

theorem depthFrom_lip (hn : 0 < n) (hf : ∀ a ∈ F, 0 ≤ a.2) (y z : Center) :
    depthFrom n F y ≤ depthFrom n F z + radius n * dist y z := by
  have hr := (radius_pos hn).le
  apply sub_le_iff_le_add.mp
  apply le_depthFrom ((sub_le_self _ (mul_nonneg hr dist_nonneg)).trans (depthFrom_cap hn hf y))
  intro a ha
  have h := dist_triangle a.1 z y
  rw [dist_comm z y] at h
  linarith only [depthFrom_le hn hf ha y,mul_le_mul_of_nonneg_left h hr]

theorem depthFrom_continuous (hn : 0 < n) (hf : ∀ a ∈ F, 0 ≤ a.2) :
    Continuous (depthFrom n F) := by
  suffices LipschitzWith (⟨radius n,(radius_pos hn).le⟩ : ℝ≥0) (depthFrom n F) from
    this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq]
  have h := depthFrom_lip hn hf z y
  rw [dist_comm z y] at h
  change |depthFrom n F y - depthFrom n F z| ≤ radius n * dist y z
  exact abs_le.mpr ⟨by linarith only [h],by linarith only [depthFrom_lip hn hf y z]⟩

theorem depthFrom_witness {z : Center} (h : z ∈ SmallDepth n (depthFrom n F) j) :
    ∃ a ∈ F, a.2 + radius n * dist a.1 z < (4:ℝ)^j := by
  change depthFrom n F z < min (√(radius n)) ((4:ℝ)^j) at h
  unfold depthFrom at h
  obtain ⟨_, (rfl | ⟨a,ha,rfl⟩), lt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
  · exact (lt_irrefl _ (lt_of_lt_of_le lt (min_le_left _ _))).elim
  · exact ⟨a,ha,lt_of_lt_of_le lt (min_le_right _ _)⟩

end Thomson.Competitor
