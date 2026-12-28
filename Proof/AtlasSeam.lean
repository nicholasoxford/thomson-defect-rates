module

public import AtlasNetwork

@[expose] public section

/-!
# Counting the exceptional points and the seam they follow

At radii below the width only isolated tips contribute. At larger
radii the same points are absorbed by a slightly wider tube about the
edge network. The two formulas agree at the change of scale.
-/
noncomputable section
namespace Thomson.Competitor
open Real Set

structure Seam (n k : ℕ) (B : ℝ) where
  tips : Finset Center
  edges : Network n
  count : (edges.count : ℝ) ≤ (B*2^k)*√(radius n)
  length : ∑ i, edges.len i ≤ (B*2^k)*radius n
  number : (tips.card : ℝ) ≤ B * radius n * (1/2:ℝ)^k
  close : ∀ p ∈ tips, p ∈ edges.near (B*4^k)

def coverCost (B : ℝ) (m : ℕ) := 6*B*16^m

namespace Seam

variable {n j k m : ℕ} {B : ℝ} (a : Seam n k B)

def region (j : ℕ) : Set Center :=
  {z | (∃ p ∈ a.tips, radius n * dist p z < 4^j) ∨
    (4:ℝ)^k < 4^j ∧ z ∈ a.edges.near ((4:ℝ)^j)}

private theorem same_scale (n : ℕ) (B : ℝ) (k : ℕ) :
    B * radius n * (1/2:ℝ)^k = B * radius n * 2^k / 4^k := by
  rw [show (1/2:ℝ) = 2/4 by norm_num,div_pow,mul_div_assoc]

theorem half_room (hm : 2*(B+1) ≤ (4:ℝ)^m) (j : ℕ) :
    B*4^j + 4^j ≤ (4:ℝ)^(j+m)/2 := by
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4^j by positivity)]

theorem cover (hn : 0 < n) (hR : 1 ≤ radius n) (hB : 0 ≤ B)
    (hm : 2*(B+1) ≤ (4:ℝ)^m) (hj : (4:ℝ)^j ≤ max 1 (4*√(radius n))) :
    CoverAt n (j+m) (a.region j) (min (coverCost B m * radius n * (1/2:ℝ)^k)
      (coverCost B m * radius n * 2^k / 4^j) / 16^m) := by
  have hr := radius_pos hn
  have room := half_room hm j
  have fits : (4:ℝ)^j ≤ (4:ℝ)^(j+m)/2 :=
    (le_add_of_nonneg_left (by positivity)).trans room
  have big : 0 ≤ coverCost B m := by unfold coverCost; positivity
  have eq := same_scale n (coverCost B m) k

  rcases le_total ((4:ℝ)^j) (4^k) with small | large
  · have better := eq.le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) small)
    rw [min_eq_left better]
    refine ⟨a.tips,a.number.trans ?_,?_⟩
    · have bound := mul_le_mul_of_nonneg_right
        (show B ≤ 6*B by linarith only [hB]) (show 0 ≤ radius n * (1/2:ℝ)^k by positivity)
      rw [coverCost]
      refine (show _ ≤ 6*B * (radius n * (1/2:ℝ)^k) by simpa only [mul_assoc] using bound).trans_eq ?_
      field_simp
    · intro z hz
      rcases hz with ⟨p,hp,near⟩ | ⟨wide,_⟩
      · exact mem_iUnion₂.mpr ⟨p,hp,near.le.trans (fits.trans (half_le_self (by positivity)))⟩
      · exact False.elim ((not_lt_of_ge small) wide)
  · have better := (div_le_div_of_nonneg_left
      (show 0 ≤ coverCost B m * radius n * 2^k by positivity) (by positivity) large).trans eq.ge
    rw [min_eq_right better]
    refine (a.edges.cover hn hR (by positivity) a.count a.length (m := m) hj).mono ?_ ?_
    · intro z hz
      rcases hz with ⟨p,hp,near⟩ | ⟨_,h⟩
      · have le := (add_le_add_left (mul_le_mul_of_nonneg_left large hB) ((4:ℝ)^j))
        exact a.edges.near_mono (le.trans room) (a.edges.near_extend (a.close p hp) near.le)
      · exact a.edges.near_mono fits h
    · rw [coverCost]
      exact le_of_eq (by field_simp)

end Seam
end Thomson.Competitor

