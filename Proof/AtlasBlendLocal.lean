module

public import AtlasBlendChain

@[expose] public section

noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Filter Topology Finset
variable {w γ : ℝ} {N : ℕ} {a : ℕ → ℝ} {z : ℝ × ℝ}

theorem split_index (sep : ∀ i j, i < j → j < N → a i + w ≤ a j)
    (hw : 0 < w) (l : ℝ) :
    ∃ j ≤ N, (∀ i < j, a i < l) ∧ ∀ i, j ≤ i → i < N → l ≤ a i := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ n ih =>
    by_cases h : a n < l
    · refine ⟨n+1,le_rfl,?_,fun i hi hi' => False.elim ((not_lt_of_ge hi) hi')⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · linarith only [h,hw,sep i n lt (Nat.lt_succ_self _)]
      exact h
    · obtain ⟨j,jle,b,c⟩ := ih (fun i k lt kn => sep i k lt (Nat.lt_succ_of_lt kn))
      refine ⟨j,Nat.le_succ_of_le jle,b,?_⟩
      intro i hi hi'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with lt|rfl
      · exact c _ hi lt
      exact le_of_not_gt h

theorem local_form (H : ℕ → ℝ × ℝ → ℝ)
    (sep : ∀ i j, i < j → j < N → a i + w ≤ a j)
    (hw : 0 < w) (hg : 0 < γ) (small : γ ≤ w/4)
    (hz : |z.2| ≤ w/4) :
    (∃ j ≤ N, (∀ i < j, a i < z.1) ∧ (∀ i, j ≤ i → i < N → z.1 ≤ a i) ∧
      patched N a γ H =ᶠ[𝓝 z] H j) ∨
    (∃ j < N, |z.1-a j| < w/4 ∧
      patched N a γ H =ᶠ[𝓝 z]
        (fun q => H j q + weight (a j) γ q*(H (j+1) q-H j q))) := by
  have far_all : ∀ᶠ q : ℝ × ℝ in 𝓝 z, ∀ i ∈ range N, w/4 ≤ |z.1-a i| →
      weight (a i) γ q = if z.1 ≤ a i then 0 else 1 := by
    rw [eventually_all_finset]
    intro i _
    by_cases h : w/4 ≤ |z.1-a i|
    · exact (far hw hg small hz h).mono (fun _ e _ => e)
    exact Eventually.of_forall (fun _ h' => (h h').elim)
  by_cases close : ∃ j < N, |z.1-a j| < w/4
  · obtain ⟨j,hj,near⟩ := close
    right
    refine ⟨j,hj,near,?_⟩
    filter_upwards [far_all] with q h
    apply between _ _ hj
    · intro i lt
      have b : a i + w/4 ≤ z.1 := by
        linarith only [sep i j lt hj,(abs_lt.mp near).1,hw]
      rw [h i (mem_range.mpr (lt_trans lt hj))
        (le_trans (by linarith only [b]) (le_abs_self _)), ite_eq_right (by linarith only [b,hw])]
    · intro i lt hi
      have b : z.1 + w/4 ≤ a i := by
        linarith only [sep j i lt hi,(abs_lt.mp near).2,hw]
      have g : w/4 ≤ |z.1-a i| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith only [b]) (le_abs_self _)
      rw [h i (mem_range.mpr hi) g,ite_eq_left (by linarith only [b,hw])]
  · push Not at close
    obtain ⟨j,hj,lo,hi⟩ := split_index sep hw z.1
    left
    refine ⟨j,hj,lo,hi,?_⟩
    filter_upwards [far_all] with q h
    apply single _ _ hj
    · intro i lt
      have t := lt_of_lt_of_le lt hj
      rw [h i (mem_range.mpr t) (close i t),ite_eq_right (not_le_of_gt (lo i lt))]
    · intro i le lt
      rw [h i (mem_range.mpr lt) (close i lt),ite_eq_left (hi i le lt)]

end Thomson.Competitor.Cylinder.Blend

