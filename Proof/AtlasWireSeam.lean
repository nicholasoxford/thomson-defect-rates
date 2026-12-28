module

public import AtlasWireSphere

@[expose] public section

/-!
# Spherical seam networks and their actual exceptional points

All internal tips are taken at their unmodified positions on the
sphere. The count uses the same subdivision as the chart. There is
no additional offset for the tips, which lie on the network itself.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.DyadicLevel.Projection
open Set Real

variable {A : DyadicLevel} {n k : ℕ} (g : Projection A n)

def tipSet (a : Wire.At A k) : Finset Center := by
  classical
  let d := (incoming a.val.edge).d
  exact (Finset.range (d.count-1)).image (fun i => g.map (a.val.point (d.finish i)))

def tips (k : ℕ) : Finset Center := by
  classical
  exact Finset.univ.biUnion (fun a : Wire.At A k => g.tipSet a)

theorem tip_card (a : Wire.At A k) :
    ((g.tipSet a).card:ℝ) ≤ A.s/(A.h*4^k) := by
  classical
  have bound := tip_count a.val.edge
  rw [show (fork a.val.edge).stem.length = k from a.property] at bound
  refine le_trans ?_ bound
  apply Nat.cast_le.mpr
  unfold tipSet
  exact Finset.card_image_le.trans ((Finset.card_range _).le.trans (Nat.sub_le _ _))

theorem tips_card (k : ℕ) :
    ((g.tips k).card:ℝ) ≤ 2*radius n*(1/2:ℝ)^k := by
  classical
  have hr := radius_pos g.size
  have hh := A.pos
  have bound : ((g.tips k).card:ℝ) ≤ ∑ a : Wire.At A k, ((g.tipSet a).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact Nat.cast_le.mpr (Finset.card_biUnion_le)
  have unit : ((1/2:ℝ)^k) = 2^k/4^k := by
    rw [show (1:ℝ)/2 = 2/4 by norm_num,div_pow]
  calc
    _ ≤ ∑ _a : Wire.At A k, A.s/(A.h*4^k) :=
      bound.trans (Finset.sum_le_sum (fun a _ => g.tip_card a))
    _ = (Fintype.card (Wire.At A k):ℝ) * (A.s/(A.h*4^k)) := by simp
    _ ≤ 2*((2:ℝ)^k*2^A.level)*(A.s/(A.h*4^k)) :=
      mul_le_mul_of_nonneg_right (Wire.level_count A k)
        (div_nonneg A.side_pos.le (by positivity))
    _ = ((2:ℝ)^A.level*A.s)*(2*radius n*(1/2:ℝ)^k) := by
      rw [unit,show radius n = 1/A.h from (eq_div_iff hh.ne').mpr
        ((mul_comm _ _).trans g.scale)]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) A.full_length

theorem tip_mem (a : Wire.At A k) (i : ℕ) (hi : i < (incoming a.val.edge).d.count-1) :
    g.map (a.val.point ((incoming a.val.edge).d.finish i)) ∈ g.tips k := by
  classical
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)⟩

theorem on_line (a : Wire.At A k) {t : ℝ} (ht : t ∈ Icc 0 A.s) :
    g.map (a.val.point t) ∈ ((g.lines k).network g.size).near 0 :=
  (g.lines k).contains g.size a t ht

theorem tips_on_line {z : Center} (hz : z ∈ g.tips k) :
    z ∈ ((g.lines k).network g.size).near 0 := by
  classical
  obtain ⟨a,_,mem⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨u,v,w⟩ := (incoming a.val.edge).d.bounds (incoming a.val.edge).b.width i
  exact g.on_line a ⟨u.trans v,w⟩

def seam (k : ℕ) : Seam n k 128 where
  tips := g.tips k
  edges := (g.lines k).network g.size
  count := by
    refine (Wire.level_count A k).trans ?_
    have a := mul_le_mul_of_nonneg_left g.fine_le (show 0 ≤ (2:ℝ)^k by positivity)
    linarith only [a,mul_nonneg (show 0 ≤ (2:ℝ)^k by positivity)
      (sqrt_nonneg (radius n))]
  length := by
    rw [Network.Batch.length]
    have hr := radius_pos g.size
    have hs := A.side_pos
    refine (mul_le_mul_of_nonneg_right (Wire.level_count A k)
      (show 0 ≤ 4*radius n*A.s by positivity)).trans ?_
    have e := mul_le_mul_of_nonneg_left A.full_length
      (show 0 ≤ (2:ℝ)^k*radius n by positivity)
    linarith only [e,show 0 ≤ (2:ℝ)^k*radius n by positivity]
  number := by
    have hr := radius_pos g.size
    exact (g.tips_card k).trans (by gcongr; norm_num)
  close := fun _ hz => Network.near_mono _ (by positivity) (g.tips_on_line hz)

end Thomson.Competitor.Cylinder.DyadicLevel.Projection
