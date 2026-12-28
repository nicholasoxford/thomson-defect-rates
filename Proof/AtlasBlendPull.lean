module

public import AtlasBlendLocal
public import AtlasScaleNorm
public import AtlasBlendBound

@[expose] public section

/-! # Use the same unmodified physical grid in all transition weights -/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Filter Topology Finset
variable {w γ : ℝ} {N : ℕ} {a : ℕ → ℝ}

def chain (N : ℕ) (a : ℕ → ℝ) (γ : ℝ) (V : Grid → Grid)
    (H : ℕ → Grid → ℝ) (q : Grid) :=
  telescope N (fun i => H i q) (fun i => weight (a i) γ (V q))

theorem pull_form (H : ℕ → Grid → ℝ) (V : Grid → Grid) {p : Grid} (hv : ContinuousAt V p)
    (sep : ∀ i j, i < j → j < N → a i + w ≤ a j)
    (hw : 0 < w) (hg : 0 < γ) (small : γ ≤ w/4)
    (hz : |(V p).2| ≤ w/4) :
    (∃ j ≤ N, (∀ i < j, a i < (V p).1) ∧ (∀ i, j ≤ i → i < N → (V p).1 ≤ a i) ∧
      chain N a γ V H =ᶠ[𝓝 p] H j) ∨
    (∃ j < N, |(V p).1-a j| < w/4 ∧
      chain N a γ V H =ᶠ[𝓝 p]
        (fun q => H j q + weight (a j) γ (V q)*(H (j+1) q-H j q))) := by
  have far_all : ∀ᶠ q : ℝ × ℝ in 𝓝 (V p), ∀ i ∈ range N, w/4 ≤ |(V p).1-a i| →
      weight (a i) γ q = if (V p).1 ≤ a i then 0 else 1 := by
    rw [eventually_all_finset]
    intro i _
    by_cases h : w/4 ≤ |(V p).1-a i|
    · exact (far hw hg small hz h).mono (fun _ e _ => e)
    exact Eventually.of_forall (fun _ h' => (h h').elim)
  by_cases close : ∃ j < N, |(V p).1-a j| < w/4
  · obtain ⟨j,hj,near⟩ := close
    right
    refine ⟨j,hj,near,?_⟩
    filter_upwards [hv.eventually far_all] with q h
    apply between (fun i => H i q) (fun i => weight (a i) γ (V q)) hj
    · intro i lt
      have b : a i + w/4 ≤ (V p).1 := by
        linarith only [sep i j lt hj,(abs_lt.mp near).1,hw]
      rw [h i (mem_range.mpr (lt_trans lt hj))
        (le_trans (by linarith only [b]) (le_abs_self _)), ite_eq_right (by linarith only [b,hw])]
    · intro i lt hi
      have b : (V p).1 + w/4 ≤ a i := by
        linarith only [sep j i lt hi,(abs_lt.mp near).2,hw]
      have g : w/4 ≤ |(V p).1-a i| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith only [b]) (le_abs_self _)
      rw [h i (mem_range.mpr hi) g,ite_eq_left (by linarith only [b,hw])]
  · push Not at close
    obtain ⟨j,hj,lo,hi⟩ := split_index sep hw (V p).1
    left
    refine ⟨j,hj,lo,hi,?_⟩
    filter_upwards [hv.eventually far_all] with q h
    apply single (fun i => H i q) (fun i => weight (a i) γ (V q)) hj
    · intro i lt
      have t := lt_of_lt_of_le lt hj
      rw [h i (mem_range.mpr t) (close i t),ite_eq_right (not_le_of_gt (lo i lt))]
    · intro i le lt
      rw [h i (mem_range.mpr lt) (close i lt),ite_eq_left (hi i le lt)]

end Thomson.Competitor.Cylinder.Blend

