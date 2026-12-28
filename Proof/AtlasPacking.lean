module

public import AtlasDisk

@[expose] public section

/-!
# Packing cells and estimating the distant centers

The disjoint cells give the counting bound even if their centers are
different from their selected sites. Summing in shells starting at the
nearest remaining center gives inverse-power tails with two powers lost.
-/
noncomputable section
namespace Thomson.Competitor
open Real MeasureTheory Set RoundCenter
attribute [local instance] sphereMeas sphereBorel

variable {n k : ℕ} {D S : ℝ}

theorem Cells.union_mass (q : Cells n k D S) (s : Finset (Fin k)) :
    (area n).real (⋃ i ∈ s, q.cell i) = (s.card : ℝ) := by
  have disj : (s : Set (Fin k)).PairwiseDisjoint q.cell :=
    fun _ _ _ _ ne => q.disj ne
  have mass (i : Fin k) : (area n).real (q.cell i) = 1 := by
    rw [measureReal_def, q.mass, ENNReal.toReal_one]
  rw [measureReal_biUnion_finset disj (fun i _ => q.meas i)
    (fun i _ => by rw [q.mass]; exact ENNReal.one_ne_top)]
  simp [mass]

theorem Cells.packing (q : Cells n k D S) (p : Center) {r : ℝ} (hr : 0 ≤ r)
    {s : Finset (Fin k)} (near : ∀ i ∈ s, radius n * dist p (q.centers i) ≤ r) :
    (s.card : ℝ) ≤ π*(r+D)^2 := by
  let : IsFiniteMeasure (area n) := by constructor; simp [area]
  have sub : (⋃ i ∈ s, q.cell i) ⊆ diskAt n (r+D) p := by
    intro z hz
    obtain ⟨i, si, hi⟩ := mem_iUnion₂.mp hz
    have tri := mul_le_mul_of_nonneg_left (dist_triangle p (q.centers i) z)
      (radius_pos q.size).le
    rw [mul_add, dist_comm (q.centers i) z] at tri
    exact tri.trans (add_le_add (near i si) (q.diameter i z hi))
  rw [← q.union_mass s]
  exact (measureReal_mono sub (measure_ne_top _ _)).trans
    (diskAt_mass q.size (add_nonneg hr q.bound_D) p)

/-- A tail with exponent m+2 in a two-dimensional packing loses two
powers. In particular m=3 gives the inverse-cube tail for fifth-order
decay of neutral-cell interactions. -/
theorem Cells.packing_tail (q : Cells n k D S) (p : Center)
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 1 ≤ r) {s : Finset (Fin k)}
    (far : ∀ i ∈ s, r ≤ radius n * dist p (q.centers i)) :
    (∑ i ∈ s, ((radius n * dist p (q.centers i))^(m+2))⁻¹) ≤ 2*π*(2+D)^2 / r^m := by
  let d (i : Fin k) := radius n * dist p (q.centers i)
  change (∑ i ∈ s, (d i ^ (m+2))⁻¹) ≤ _
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,least⟩ := s.exists_min_image d ne
      have lower : r ≤ d i := far i hi
      have one : 1 ≤ d i := hr.trans lower
      have pos : 0 < d i := zero_lt_one.trans_le one
      let a := s.filter fun j => d j ≤ 2*d i
      let b := s.filter fun j => ¬ d j ≤ 2*d i
      have card : (a.card : ℝ) ≤ π*((2+D)*d i)^2 := by
        have bound : 2*d i + D ≤ (2+D)*d i := by
          linarith only [mul_le_mul_of_nonneg_left one q.bound_D]
        refine (q.packing p (by positivity : 0 ≤ 2*d i) (s := a)
          (fun j hj => (Finset.mem_filter.mp hj).2)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg (by positivity) q.bound_D) bound 2) pi_pos.le
      have head : (∑ j ∈ a, (d j ^ (m+2))⁻¹) ≤ π*(2+D)^2 / (d i)^m := by
        calc
          _ ≤ ∑ _j ∈ a, (d i ^ (m+2))⁻¹ := by
            refine Finset.sum_le_sum fun j hj => inv_anti₀ (by positivity) ?_
            exact pow_le_pow_left₀ pos.le (least j (Finset.mem_filter.mp hj).1) _
          _ = a.card * (d i ^ (m+2))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ π*((2+D)*d i)^2 * (d i ^ (m+2))⁻¹ :=
            mul_le_mul_of_nonneg_right card (by positivity)
          _ = _ := by rw [pow_add, mul_pow]; field_simp
      have sub : b ⊂ s := Finset.filter_ssubset.mpr ⟨i,hi,not_not.mpr (by linarith only [pos])⟩
      have tail : (∑ j ∈ b, (d j ^ (m+2))⁻¹) ≤ π*(2+D)^2 / (d i)^m := by
        refine (ih b sub (by linarith only [one] : 1 ≤ 2*d i)
          (fun j hj => (not_le.mp (Finset.mem_filter.mp hj).2).le)).trans ?_
        have pow2 : (2:ℝ) ≤ 2^m := by
          simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
        rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have h := mul_le_mul_of_nonneg_right pow2
          (show 0 ≤ π*(2+D)^2 * d i ^ m by positivity)
        linarith only [h]
      rw [← Finset.sum_filter_add_sum_filter_not (s := s) (fun j => d j ≤ 2*d i)]
      refine (add_le_add head tail).trans ?_
      rw [← add_div, ← two_mul, ← mul_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le hr) _)
        (pow_le_pow_left₀ (zero_le_one.trans hr) lower _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty]
      have := zero_lt_one.trans_le hr
      positivity

end Thomson.Competitor

