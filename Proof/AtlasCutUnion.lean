module

public import AtlasBatch

@[expose] public section

/-!
# A common depth for finitely many initial patches

The initial networks and the seam networks at each level are combined
without needing any disjointness. The resulting depth is bounded above
by every patch depth. Only the fixed number of initial patches enters
the estimates.
-/
noncomputable section
namespace Thomson.Competitor
open Set Real

variable {ι : Type} [Fintype ι] {n k K : ℕ} {B : ℝ}

namespace Seam

def gather (a : ι → Seam n k B) (hb : 0 ≤ B)
    [Nonempty ι] : Seam n k (Fintype.card ι*B) := by
  classical
  have bound : B ≤ Fintype.card ι*B := le_mul_of_one_le_left hb
    (by exact_mod_cast Fintype.card_pos (α := ι))
  refine ⟨Finset.univ.biUnion (fun i => (a i).tips),Network.combine (fun i => (a i).edges),
    ?_,?_,?_,?_⟩
  · rw [Network.combine_count]
    exact (Finset.sum_le_sum (fun i _ => (a i).count)).trans_eq
      (by simp [mul_assoc])
  · rw [Network.combine_length]
    exact (Finset.sum_le_sum (fun i _ => (a i).length)).trans_eq
      (by simp [mul_assoc])
  · calc
      _ ≤ ∑ i, ((a i).tips.card:ℝ) := by
        rw [←Nat.cast_sum]
        exact Nat.cast_le.mpr Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, B*radius n*(1/2:ℝ)^k :=
        Finset.sum_le_sum (fun i _ => (a i).number)
      _ = _ := by simp [mul_assoc]
  · intro z hz
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hz
    exact Network.combine_near (fun i => (a i).edges) i
      ((a i).edges.near_mono (mul_le_mul_of_nonneg_right bound (by positivity)) ((a i).close z h))

end Seam

namespace Cuts

variable [Nonempty ι] (a : ι → Cuts n K B)

def gather : Cuts n K (Fintype.card ι*B) := by
  let i : ι := Classical.arbitrary _
  have hb := (a i).pos
  refine ⟨(a i).size,(a i).large,mul_nonneg (Nat.cast_nonneg _) hb,
    Network.combine (fun j => (a j).initial),?_,?_,fun j => Seam.gather (fun r => (a r).level j) hb⟩
  · rw [Network.combine_count]
    exact (Finset.sum_le_sum (fun j _ => (a j).count)).trans_eq
      (by simp [mul_assoc])
  · rw [Network.combine_length]
    exact (Finset.sum_le_sum (fun j _ => (a j).length)).trans_eq
      (by simp [mul_assoc])

theorem gather_sources (i : ι) : (a i).sources ⊆ (gather a).sources := by
  classical
  rintro p (⟨zero,initial⟩|⟨j,lt,⟨zero,tip⟩|⟨level,line⟩⟩)
  · exact Or.inl ⟨zero,Network.combine_near (fun r => (a r).initial) i initial⟩
  · exact Or.inr ⟨j,lt,Or.inl ⟨zero,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,tip⟩⟩⟩
  · exact Or.inr ⟨j,lt,Or.inr ⟨level,
      Network.combine_near (fun r => ((a r).level j).edges) i line⟩⟩

theorem gather_le (i : ι) (z : Center) : (gather a).d z ≤ (a i).d z := by
  apply le_depthFrom (depthFrom_cap (gather a).size (gather a).offsets z)
  intro p hp
  exact depthFrom_le (gather a).size (gather a).offsets (gather_sources a i hp) z

end Cuts
end Thomson.Competitor
