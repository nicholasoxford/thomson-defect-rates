module

public import AtlasSeam
public import AtlasDepth

@[expose] public section

/-!
# Depth from the cuts, edge networks and exceptional points

The estimates hold for every finite number of levels. In particular
there is no logarithmic loss from summing over the seams.
-/
noncomputable section
namespace Thomson.Competitor
open Real Set MeasureTheory
attribute [local instance] sphereMeas sphereBorel

structure Cuts (n K : ℕ) (B : ℝ) where
  size : 0 < n
  large : 1 ≤ radius n
  pos : 0 ≤ B
  initial : Network n
  count : (initial.count : ℝ) ≤ B*√(radius n)
  length : ∑ i, initial.len i ≤ B*radius n
  level : ∀ k : ℕ, Seam n k B

namespace Cuts

variable {n K m : ℕ} {B : ℝ} (a : Cuts n K B)

def sources : Set (Center × ℝ) :=
  {p | (p.2 = 0 ∧ p.1 ∈ a.initial.near 0) ∨
    ∃ k < K, (p.2 = 0 ∧ p.1 ∈ (a.level k).tips) ∨
      (p.2 = 4^k ∧ p.1 ∈ (a.level k).edges.near 0)}

theorem offsets : ∀ p ∈ a.sources, 0 ≤ p.2 := by
  rintro p (⟨h,_⟩ | ⟨k,_,⟨h,_⟩ | ⟨h,_⟩⟩)
  all_goals rw [h]
  all_goals positivity

def d := depthFrom n a.sources

theorem continuous : Continuous a.d := depthFrom_continuous a.size a.offsets

theorem nonneg : ∀ z, 0 ≤ a.d z := depthFrom_nonneg a.size a.offsets

theorem lip : ∀ y z, a.d y ≤ a.d z + radius n * dist y z := depthFrom_lip a.size a.offsets

theorem regions (j : ℕ) :
    SmallDepth n a.d j ⊆ a.initial.near (4^j) ∪
      ⋃ k ∈ Finset.range K, (a.level k).region j := by
  intro z hz
  obtain ⟨p,hp,dist⟩ := depthFrom_witness hz
  rcases hp with ⟨eq,u⟩ | ⟨k,hk,u⟩
  · rw [eq,zero_add] at dist
    exact Or.inl (by simpa only [zero_add] using a.initial.near_extend u dist.le)
  · refine Or.inr (mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,?_⟩)
    rcases u with ⟨eq,t⟩ | ⟨eq,e⟩
    · rw [eq,zero_add] at dist
      exact Or.inl ⟨p.1,t,dist⟩
    · rw [eq] at dist
      have hr := radius_pos a.size
      have len := (mul_nonneg hr.le (dist_nonneg (x := p.1) (y := z)))
      have hi := (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 4^k)).trans dist.le
      exact Or.inr ⟨(le_add_of_nonneg_right len).trans_lt dist,
        by simpa only [zero_add] using (a.level k).edges.near_extend e hi⟩


theorem tubes (hm : 2*(B+1) ≤ (4:ℝ)^m) : TubeData n a.d (coverCost B m) := by
  intro j hj
  refine ⟨K,⟨⟨a.initial.near (4^j),fun k => (a.level k).region j,a.regions j,m,?_,
    fun k _ => (a.level k).cover a.size a.large a.pos hm hj⟩⟩⟩
  refine (a.initial.cover a.size a.large a.pos a.count a.length (m := m) hj).mono ?_ ?_
  · have hp := a.pos
    exact a.initial.near_mono ((le_add_of_nonneg_left (by positivity)).trans (Seam.half_room hm j))
  · unfold coverCost
    exact le_of_eq (by field_simp)

theorem weighted_area (hm : 2*(B+1) ≤ (4:ℝ)^m) :
    (∫ z, ((1+a.d z)^2)⁻¹ ∂area n) ≤ (scale^2 + 16*(4*(π*coverCost B m)))*radius n := by
  have hB := a.pos
  exact atlas_area a.size (by unfold coverCost; positivity) a.continuous a.nonneg (a.tubes hm)

end Cuts
end Thomson.Competitor

