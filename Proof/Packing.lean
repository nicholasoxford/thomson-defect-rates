module

public import HexMarking

@[expose] public section

/-!
# Packing passing sites near a failed center

The only geometric premise retained in the lower count is the assertion
that a clean center has mesh degree six. A five-by-five-by-five grid in
ambient Euclidean space gives an explicit packing constant.
-/

noncomputable section
namespace Thomson.Marking

variable {n : ℕ} {σ : ℝ} {u v w : ℝ}

private def axis (σ u w : ℝ) : ℝ := 2 * (u - w) / σ + 5/2

private theorem axis_range (pos : 0 < σ) (near : dist u w ≤ 11/10 * σ) :
    0 ≤ axis σ u w ∧ axis σ u w < 5 := by
  rw [Real.dist_eq, abs_le] at near
  have lo : -(11/5) ≤ 2 * (u - w) / σ := (le_div_iff₀ pos).mpr (by linarith)
  have hi : 2 * (u - w) / σ ≤ 11/5 := (div_le_iff₀ pos).mpr (by linarith)
  unfold axis
  constructor <;> linarith

private def bin (σ u w : ℝ) : ℕ := ⌊axis σ u w⌋₊

private theorem bin_lt (pos : 0 < σ) (near : dist u w ≤ 11/10 * σ) :
    bin σ u w < 5 := by
  obtain ⟨lo, hi⟩ := axis_range pos near
  exact (Nat.floor_lt lo).mpr (by norm_num; exact hi)

private theorem same_bin (pos : 0 < σ) (nearU : dist u w ≤ 11/10 * σ)
    (nearV : dist v w ≤ 11/10 * σ) (same : bin σ u w = bin σ v w) :
    dist u v ≤ σ / 2 := by
  have loU := Nat.floor_le (axis_range pos nearU).1
  have loV := Nat.floor_le (axis_range pos nearV).1
  have hiU := Nat.lt_floor_add_one (axis σ u w)
  have hiV := Nat.lt_floor_add_one (axis σ v w)
  unfold bin at same
  rw [same] at loU hiU
  have diff : axis σ u w - axis σ v w = 2 * (u-v) / σ := by
    unfold axis
    ring
  have lo : -1 ≤ 2 * (u-v) / σ := by linarith
  have hi : 2 * (u-v) / σ ≤ 1 := by linarith
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [(le_div_iff₀ pos).mp lo, (div_le_iff₀ pos).mp hi]

/-- A packing bound for any set of labeled points, independent of the
sphere constraint. Distinct points are at least 0.9 σ apart and each is
at most 1.1 σ from z. The cells have diameter at most √3 σ / 2. -/
theorem gridPacking (x : Config n) (z : Point) (s : Finset (Fin n))
    (pos : 0 < σ) (near : ∀ i ∈ s, dist (x i) z ≤ 11/10 * σ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 9/10 * σ ≤ dist (x i) (x j)) :
    s.card ≤ 125 := by
  have coord (i : ↥s) (a : Fin 3) : dist (x i.val a) (z a) ≤ 11/10 * σ :=
    (PiLp.dist_apply_le (x i.val) z a).trans (near i.val i.property)
  let cell : ↥s → (Fin 3 → Fin 5) := fun i a =>
    ⟨bin σ (x i.val a) (z a), bin_lt pos (coord i a)⟩
  have inj : Function.Injective cell := by
    intro i j same
    apply Subtype.ext
    by_contra different
    have lower := sep i.val i.property j.val j.property different
    have axisBound (a : Fin 3) : dist (x i.val a) (x j.val a) ^ 2 ≤ (σ/2)^2 := by
      have hit : bin σ (x i.val a) (z a) = bin σ (x j.val a) (z a) :=
        congrArg Fin.val (congrFun same a)
      exact pow_le_pow_left₀ dist_nonneg (same_bin pos (coord i a) (coord j a) hit) 2
    have square := pow_le_pow_left₀ (by positivity) lower 2
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at square
    nlinarith only [axisBound 0, axisBound 1, axisBound 2, square, sq_pos_of_pos pos]
  have card := Fintype.card_le_of_injective cell inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at card
  exact card

/-- Include every site in the radial band up to its outer radius, so
ties require no choice rule. At a passing center the inner radius is
automatic. -/
def candidates (x : Config n) (η : ℝ) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j =>
    decide (j ≠ i ∧ dist (x i) (x j) ≤ (1 + η) * spacing n))

variable {x : Config n} {η : ℝ} {i j : Fin n}

theorem mem_candidates :
    j ∈ candidates x η i ↔ j ≠ i ∧ dist (x i) (x j) ≤ (1 + η) * spacing n := by
  simp only [candidates, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private theorem passes_iff {p : Fin n → Prop} : failure p i = false ↔ p i := by
  simp [failure]

/-- At most 125 passing centers can have a given site inside their
outer radius. No feasibility or minimal-energy assumption is needed. -/
theorem radialPacking (x : Config n) (j : Fin n) (tol : η ≤ 1/10) :
    (incoming (List.finRange n) (failure (Radial x η)) (candidates x η) j).length ≤ 125 := by
  let centers := incoming (List.finRange n) (failure (Radial x η)) (candidates x η) j
  have unique : centers.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have mem (i : Fin n) (hi : i ∈ centers.toFinset) :
      Radial x η i ∧ j ∈ candidates x η i := by
    simp only [centers, List.mem_toFinset, incoming, List.mem_filter, List.mem_finRange,
      true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, passes_iff] at hi
    exact hi
  have pos := positive_spacing j
  rw [← List.toFinset_card_of_nodup unique]
  apply gridPacking x (x j) centers.toFinset pos
  · intro i hi
    exact (mem_candidates.mp (mem i hi).2).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) pos.le)
  · intro i _ k hk ne
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith : 9/10 ≤ 1-η) pos.le).trans
      ((mem k hk).1.1 i ne)

/-- The remaining local geometry needed by this lower estimate.
The outer-radius version of cleanliness is sufficient even if ties occur. -/
def CleanDegree (x : Config n) (η : ℝ) (mesh : Fin n → List (Fin n)) : Prop :=
  ∀ i, Radial x η i →
    (∀ j, j ≠ i → dist (x i) (x j) ≤ (1+η)*spacing n → Radial x η j) →
    (mesh i).length = 6

theorem CleanDegree.radialCount {mesh : Fin n → List (Fin n)}
    (clean : CleanDegree x η mesh) (tol : η ≤ 1/10) :
    ((List.finRange n).filter (irregular mesh)).length ≤
      126 * exceptions (Radial x η) := by
  apply radialLower (R := 125) (chosen := candidates x η) (List.nodup_finRange n)
  · exact fun _ _ _ j _ => List.mem_finRange j
  · exact fun j _ _ => radialPacking x j tol
  · intro i _ pass allPass
    apply clean i (passes_iff.mp pass)
    exact fun j ne near => passes_iff.mp (allPass j (mem_candidates.mpr ⟨ne, near⟩))

theorem CleanDegree.hexCount {mesh : Fin n → List (Fin n)}
    (clean : CleanDegree x η mesh) (nonneg : 0 ≤ η) (tol : η ≤ 1/10) :
    ((List.finRange n).filter (irregular mesh)).length ≤
      126 * exceptions (Hexagon x η) :=
  (clean.radialCount tol).trans (Nat.mul_le_mul_left _ (exceptions_mono
    (fun _ good => good.radial nonneg)))

end Thomson.Marking
