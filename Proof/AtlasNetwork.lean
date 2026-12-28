module

public import AtlasArcs

@[expose] public section

/-!
# Counting covers for a finite network of arcs

Sampling each arc separately costs one disk per arc and at most two
additional disks per unit of length measured in probe radii.
-/
noncomputable section
namespace Thomson.Competitor
open Real Set RoundCenter

structure Network (n : ℕ) where
  count : ℕ
  len : Fin count → ℝ
  path : Fin count → ℝ → Center
  nonneg : ∀ i, 0 ≤ len i
  speed : ∀ i, ∀ t ∈ Icc 0 (len i), ∀ s ∈ Icc 0 (len i),
    radius n * dist (path i t) (path i s) ≤ |t-s|

namespace Network

variable {n : ℕ} (a : Network n)

def near (r : ℝ) : Set Center :=
  {z | ∃ i, ∃ t ∈ Icc 0 (a.len i), radius n * dist (a.path i t) z ≤ r}

theorem near_mono {r s : ℝ} (le : r ≤ s) : a.near r ⊆ a.near s := by
  rintro z ⟨i,t,ht,hz⟩
  exact ⟨i,t,ht,hz.trans le⟩

theorem near_extend {r s : ℝ} {z y : Center} (hz : z ∈ a.near r)
    (hy : radius n * dist z y ≤ s) : y ∈ a.near (r+s) := by
  obtain ⟨i,t,ht,close⟩ := hz
  have nn : 0 ≤ radius n := by unfold radius scale; positivity
  have tri := mul_le_mul_of_nonneg_left (dist_triangle (a.path i t) z y) nn
  rw [mul_add] at tri
  exact ⟨i,t,ht,tri.trans (add_le_add close hy)⟩

theorem cover_raw (hn : 0 < n) (j : ℕ) :
    CoverAt n j (a.near ((4:ℝ)^j/2)) (a.count + 2*(∑ i, a.len i) / (4:ℝ)^j) := by
  let F (i : Fin a.count) := {z | ∃ t ∈ Icc 0 (a.len i),
    radius n * dist (a.path i t) z ≤ (4:ℝ)^j / 2}
  have arc (i : Fin a.count) (_ : i ∈ (Finset.univ : Finset (Fin a.count))) :
      CoverAt n j (F i) (1 + 2*a.len i / (4:ℝ)^j) :=
    CoverAt.arc hn (a.nonneg i) (a.path i) (a.speed i) Subset.rfl
  refine (CoverAt.biUnion Finset.univ arc).mono ?_ ?_
  · rintro z ⟨i,hz⟩
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hz⟩
  · rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    simp

theorem cover (hn : 0 < n) (hR : 1 ≤ radius n) {B : ℝ} (hB : 0 ≤ B)
    (hcount : (a.count:ℝ) ≤ B*√(radius n)) (hlen : ∑ i, a.len i ≤ B*radius n)
    {j m : ℕ} (hj : (4:ℝ)^j ≤ max 1 (4*√(radius n))) :
    CoverAt n (j+m) (a.near ((4:ℝ)^(j+m)/2)) (6*B*radius n / 4^j) := by
  have hs : 1 ≤ √(radius n) := by simpa using Real.sqrt_le_sqrt hR
  have probe : (4:ℝ)^j ≤ 4*√(radius n) := by
    rwa [max_eq_right (by linarith only [hs] : 1 ≤ 4*√(radius n))] at hj
  have count_le : (a.count:ℝ) ≤ 4*B*radius n / (4:ℝ)^j := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul hcount probe (by positivity) (by positivity)).trans_eq ?_
    rw [show B*√(radius n)*(4*√(radius n)) = 4*B*(√(radius n))^2 by ring,
      Real.sq_sqrt (radius_pos hn).le]
  have length_le : 2*(∑ i, a.len i) / (4:ℝ)^(j+m) ≤ 2*(B*radius n) / (4:ℝ)^j := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num))
      (by positivity : 0 ≤ (4:ℝ)^(j+m))).trans ?_
    have pos := radius_pos hn
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right j m))
  apply (a.cover_raw hn (j+m)).weaken
  exact (add_le_add count_le length_le).trans_eq (by ring)

end Network
end Thomson.Competitor
