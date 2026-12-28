module

public import AtlasTubes

@[expose] public section

/-!
# Covering neighborhoods of short arcs

At scale 4^j, sample a unit-speed or slower arc at spacing 4^j/2.
The remaining half of the radius covers the transverse displacement.
-/
noncomputable section
namespace Thomson.Competitor
open Set RoundCenter

variable {n j : ℕ} {U V : Set Center} {B C : ℝ}

theorem CoverAt.mono (h : CoverAt n j U B) (sub : V ⊆ U) (le : B ≤ C) :
    CoverAt n j V C := by
  obtain ⟨s, card, cover⟩ := h
  exact ⟨s, card.trans le, sub.trans cover⟩

theorem CoverAt.subset (h : CoverAt n j U B) (sub : V ⊆ U) :
    CoverAt n j V B := h.mono sub le_rfl

theorem CoverAt.weaken (h : CoverAt n j U B) (le : B ≤ C) :
    CoverAt n j U C := h.mono (Subset.rfl) le

theorem CoverAt.union (h : CoverAt n j U B) (k : CoverAt n j V C) :
    CoverAt n j (U ∪ V) (B+C) := by
  classical
  obtain ⟨s, cs, hs⟩ := h
  obtain ⟨t, ct, ht⟩ := k
  refine ⟨s ∪ t, ?_, ?_⟩
  · have card : ((s ∪ t).card : ℝ) ≤ s.card + (t.card : ℝ) := by
      exact_mod_cast Finset.card_union_le s t
    exact card.trans (add_le_add cs ct)
  · intro z hz
    rcases hz with hz | hz
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hs hz)
      exact mem_iUnion₂.mpr ⟨p, Finset.mem_union_left _ hp, hzp⟩
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (ht hz)
      exact mem_iUnion₂.mpr ⟨p, Finset.mem_union_right _ hp, hzp⟩

theorem CoverAt.biUnion {ι : Type*} (s : Finset ι) {F : ι → Set Center} {c : ι → ℝ}
    (h : ∀ i ∈ s, CoverAt n j (F i) (c i)) :
    CoverAt n j (⋃ i ∈ s, F i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have union := (h i (Finset.mem_insert_self _ _)).union
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    apply union.subset
    intro z hz
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hz
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Or.inl hzk
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,hk,hzk⟩)

/-- Disks with centers sampled at all integer multiples of the half-radius
up to and including b suffice, including when the arc has zero length. -/
theorem CoverAt.arc (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) (γ : ℝ → Center)
    (speed : ∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 b, radius n * dist (γ t) (γ s) ≤ |t-s|)
    (near : U ⊆ {z | ∃ t ∈ Icc 0 b, radius n * dist (γ t) z ≤ (4:ℝ)^j / 2}) :
    CoverAt n j U (1 + 2*b / (4:ℝ)^j) := by
  classical
  let r := (4:ℝ)^j / 2
  have hr : 0 < r := by unfold r; positivity
  let N := ⌊b/r⌋₊
  let sample (k : ℕ) := γ (k*r)
  refine ⟨(Finset.range (N+1)).image sample, ?_, ?_⟩
  · have card := Nat.cast_le (α := ℝ) |>.mpr
      (Finset.card_image_le (s := Finset.range (N+1)) (f := sample))
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at card
    refine card.trans ((add_le_add_left (Nat.floor_le (div_nonneg hb hr.le)) 1).trans_eq ?_)
    unfold r
    field_simp
    ring
  · intro z hz
    obtain ⟨t, ht, close⟩ := near hz
    let k := ⌊t/r⌋₊
    have hk : k ≤ N := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hr.le)
    have pos : 0 ≤ (k:ℝ)*r := by positivity
    have low : (k:ℝ)*r ≤ t :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg ht.1 hr.le))
    have high : t < ((k:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t/r))
    have step := speed (k*r) ⟨pos,low.trans ht.2⟩ t ht
    rw [abs_of_nonpos (sub_nonpos.mpr low)] at step
    have dist_le : radius n * dist (sample k) (γ t) ≤ r :=
      step.trans (by linarith only [high])
    refine mem_iUnion₂.mpr ⟨sample k, Finset.mem_image_of_mem sample
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), ?_⟩
    have tri := mul_le_mul_of_nonneg_left (dist_triangle (sample k) (γ t) z)
      (radius_pos hn).le
    rw [mul_add] at tri
    exact tri.trans ((add_le_add dist_le close).trans_eq (add_halves _))

end Thomson.Competitor
