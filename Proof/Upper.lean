module

public import Marking
public import Coulomb

@[expose] public section

/-!
# Real-valued upper estimate for the local hexagon criterion

The parameters S and P bound the edge cost and number of short pairs after
division by √n. The per-edge threshold t is positive and may depend on the
tolerance. All three estimates below are pointwise in n.
-/

noncomputable section
namespace Thomson.Marking

/-- The finite mesh data and geometric estimates used for one configuration.
The list of sites is fixed, so the distinction between marks and distinct
failures is enforced by construction. -/
structure Input {n : ℕ} (fail : Fin n → Bool) (D : ℕ) (S P t : ℝ) where
  edges : List (Edge (Fin n))
  mesh : Fin n → List (Fin n)
  shortPairs : List (Fin n × Fin n)
  bad : Edge (Fin n) → Bool
  cost : Edge (Fin n) → ℝ
  degree : ∀ p ∈ shortPairs, (mesh p.1).length ≤ D ∧ (mesh p.2).length ≤ D
  localPass : PassesOffMarks (List.finRange n) mesh edges bad shortPairs fail
  positive : 0 < t
  nonneg : ∀ e ∈ edges, 0 ≤ cost e
  pays : ∀ e ∈ edges, bad e = true → t ≤ cost e
  edgeBudget : (edges.map cost).sum ≤ S * Real.sqrt (n : ℝ)
  pairBudget : (shortPairs.length : ℝ) ≤ P * Real.sqrt (n : ℝ)

def rate (D : ℕ) (S P t : ℝ) : ℝ := 4*S/t + 2*((D : ℝ)+1)*P

theorem realMany (t : ℝ) (k : ℕ) : many t k = (k : ℝ) * t := by
  induction k with
  | zero => simp [many]
  | succ k ih => rw [many, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem realTotal {E : Type} (f : E → ℝ) (es : List E) :
    total f es = (es.map f).sum := by
  induction es with
  | nil => simp [total]
  | cons e es ih => rw [total, ih, List.map_cons, List.sum_cons]

theorem realOrderLaws : OrderLaws ℝ :=
  ⟨le_refl, le_trans, zero_add, add_assoc, add_le_add⟩

variable {n : ℕ} {fail : Fin n → Bool} {D : ℕ} {S P t : ℝ}

/-- Number of anomalous edges times the threshold is bounded by the
total squared-error budget. -/
theorem Input.badBound (h : Input fail D S P t) :
    ((h.edges.filter h.bad).length : ℝ) ≤ S / t * Real.sqrt (n : ℝ) := by
  have charged := thresholdCount realOrderLaws h.nonneg h.pays
  rw [realMany, realTotal] at charged
  rw [div_mul_eq_mul_div, le_div_iff₀ h.positive]
  exact le_trans charged h.edgeBudget

/-- The finite upper bound with an explicit constant. A bound for all
minimizers requires the same constants at all sufficiently large sizes. -/
theorem Input.bound (h : Input fail D S P t) :
    (((List.finRange n).filter fail).length : ℝ) ≤ rate D S P t * Real.sqrt (n : ℝ) := by
  have count := (Nat.cast_le (α := ℝ)).mpr
    (hexUpper (List.nodup_finRange n) h.degree h.localPass)
  push_cast at count
  apply le_trans count
  have hb := mul_le_mul_of_nonneg_left h.badBound (show (0 : ℝ) ≤ 4 by norm_num)
  have hp := mul_le_mul_of_nonneg_left h.pairBudget
    (show (0 : ℝ) ≤ 2*((D : ℝ)+1) by positivity)
  apply le_trans (add_le_add hb hp)
  unfold rate
  exact le_of_eq (by ring)

end Thomson.Marking
