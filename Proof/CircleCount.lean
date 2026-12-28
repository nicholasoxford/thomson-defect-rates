module

public import CircleNeighbors

@[expose] public section

/-!
# From short-pair penalties and failed probe rings to the capped cost

R i can be any nonnegative bound on each relative squared chord
error from site i to a site up to 1.64 target spacings away.
This allows a uniform correction once per row, even in a cluster.
-/
noncomputable section
namespace Thomson.CircleSix
open Real
open Trade (cap cost)
open scoped Classical
variable {n : ℕ} {x : Config n} {i j : Fin n} {R : Fin n → ℝ}

structure RowBound (x : Config n) (R : Fin n → ℝ) : Prop where
  nn : ∀ i, 0 ≤ R i
  pair : ∀ i, ∀ j ∈ nearby x i,
    (dist (x i) (x j) - spacing n)^2 ≤ R i * spacing n ^ 2

def misses (x : Config n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => Regular x i ∧ ¬Ring x i)

def payers (x : Config n) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => Regular x i ∧ j ∈ nearby x i)

theorem apart (reg : Regular x i) (ne : i ≠ j) :
    9/10*spacing n ≤ dist (x i) (x j) := by
  by_cases h : dist (x i) (x j) ≤ 164/100*spacing n
  · linarith only [(reg j (mem.mpr ⟨ne.symm,h⟩)).1, spacing_nonneg n]
  · linarith only [h, spacing_nonneg n]

theorem payers_card (x : Config n) (j : Fin n) : (payers x j).card ≤ 125 := by
  refine Marking.gridPacking x (x j) _ (Marking.positive_spacing j) ?_ ?_
  · intro i hi
    obtain ⟨reg,near⟩ := (Finset.mem_filter.mp hi).2
    linarith only [(reg _ near).2,spacing_nonneg n]
  · intro i hi k _ ne
    exact apart (Finset.mem_filter.mp hi).2.1 ne

theorem RowBound.close (h : RowBound x R) (hit : j ∈ nearby x i) :
    |dist (x i) (x j) - spacing n| ≤ √(R i)*spacing n := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (spacing_nonneg n))).mp
  rw [sq_abs,mul_pow,sq_sqrt (h.nn i)]
  exact h.pair i j hit

theorem RowBound.small (h : RowBound x R) (low : R i ≤ cap^2) : Regular x i := by
  have rt : √(R i) ≤ 1/1000 := by
    apply (sqrt_le_iff).mpr
    exact ⟨by norm_num, low.trans (by norm_num [cap])⟩
  intro j hj
  have band := abs_le.mp ((h.close hj).trans (mul_le_mul_of_nonneg_right rt (spacing_nonneg n)))
  constructor <;> linarith only [band.1,band.2]

def due (x : Config n) (R : Fin n → ℝ) (i : Fin n) :=
  ∑ j : Fin n, if i ∈ payers x j then R j else 0

theorem due_sum (x : Config n) (nn : ∀ i, 0 ≤ R i) :
    ∑ i, due x R i ≤ 125 * ∑ j, R j := by
  unfold due
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have e : (Finset.univ.filter fun i => i ∈ payers x j) = payers x j := by ext; simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast payers_card x j) (nn j)

theorem cost_point (unit : ∀ j, ‖x j‖ = 1) (small : spacing n ≤ 1/100)
    (h : RowBound x R) (i : Fin n) :
    (min (Cumulative.error x i) cap)^2 ≤ R i + due x R i +
      if i ∈ misses x then cap^2 else 0 := by
  have nn := h.nn i
  have charge (j : Fin n) : 0 ≤ if i ∈ payers x j then R j else 0 :=
    ite_nonneg (h.nn j) le_rfl
  have dp : 0 ≤ due x R i := Finset.sum_nonneg (fun j _ => charge j)
  have mn := le_min (Cumulative.error_nonneg x i) (show 0 ≤ cap by norm_num [cap])
  have limit := pow_le_pow_left₀ mn (min_le_right _ cap) 2
  split
  · linarith only [limit,dp,nn]
  next clear =>
    rw [add_zero]
    by_cases low : R i + due x R i ≤ cap^2
    · have reg := h.small (show R i ≤ cap^2 by linarith only [dp,low])
      have ring : Ring x i := by
        by_contra fail
        exact clear (Finset.mem_filter.mpr ⟨Finset.mem_univ _,reg,fail⟩)
      have adj (j : Fin n) (near : j ∈ nearby x i) : Regular x j := by
        have inc : i ∈ payers x j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,reg,near⟩
        have z := Finset.single_le_sum (f := fun k => if i ∈ payers x k then R k else 0)
          (fun k _ => charge k) (Finset.mem_univ j)
        rw [ite_eq_left inc] at z
        have paid : R j ≤ due x R i := z
        exact h.small (by linarith only [paid,nn,low])
      have passed := radial_of_six (six_nearby unit small reg adj ring) (sqrt_nonneg (R i))
        (fun _ hit => h.close hit)
      have e := Cumulative.error_le_of_radial (sqrt_nonneg _) passed
      have sq := pow_le_pow_left₀ mn ((min_le_left _ cap).trans e) 2
      rw [sq_sqrt nn] at sq
      exact sq.trans (le_add_of_nonneg_right dp)
    · exact limit.trans (le_of_not_ge low)

theorem cost_total (x : Ground n) (small : spacing n ≤ 1/100)
    (h : RowBound x.val R) :
    cost n x ≤ 126 * (∑ i, R i) + ((misses x.val).card : ℝ)*cap^2 := by
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cost_point x.property.1.2 small h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at bound
  have e : (Finset.univ.filter fun i => i ∈ misses x.val) = misses x.val := by ext; simp
  rw [e] at bound
  unfold cost StrainCounts.C Trade.errors
  linarith only [bound,due_sum x.val h.nn]

end Thomson.CircleSix
