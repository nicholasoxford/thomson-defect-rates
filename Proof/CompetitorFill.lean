module

public import CompetitorShell

@[expose] public section

/-!
# Filling the leftover area by conditional expectations

Given any fixed distinct sites, complete to the requested size using an
arbitrary probability measure dominated by a finite multiple of area.
At each step choose a new point outside all previous sites. The resulting
ordered energy is at most the independent sampling expectation. The proof
does not construct a product of a variable number of probability spaces.
-/

noncomputable section
namespace Thomson.Competitor
open MeasureTheory Real Set RoundCenter
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

variable {n k m : ℕ} {ν : Measure Center}

def raw (x : Fin k → Center) := ∑ i, ∑ j, K (x i) (x j)
def cross (x : Fin k → Center) (ν : Measure Center) := ∑ i, pot ν (x i)

theorem raw_cons (x : Fin k → Center) (z : Center) :
    raw (Fin.cons z x) = raw x + 2 * ∑ i, K (x i) z := by
  have h : K z z = 0 := by simp [K]
  unfold raw
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h, zero_add, Finset.sum_add_distrib]
  rw [show (∑ i, K z (x i)) = ∑ i, K (x i) z by
    exact Finset.sum_congr rfl fun _ _ => K_symm _ _]
  ring

theorem cross_cons (x : Fin k → Center) (z : Center) :
    cross (Fin.cons z x) ν = pot ν z + cross x ν := by
  simp [cross, Fin.sum_univ_succ]

/-- Conditional expectation for the remaining m points. -/
def expected (x : Fin k → Center) (ν : Measure Center) (m : ℕ) :=
  raw x + 2 * m * cross x ν + m * ((m:ℝ)-1) * pairing ν ν

theorem pick [IsProbabilityMeasure ν] (dom : ν ≤ area n) (x : Fin k → Center) (m : ℕ) :
    ∃ z ∉ range x, expected (Fin.cons z x) ν m ≤ expected x ν (m+1) := by
  have ik (i : Fin k) (_ : i ∈ Finset.univ) : Integrable (K (x i)) ν :=
    (area_int (x i) n).mono_measure dom
  have left := integrable_finsetSum _ ik
  have right := (pot_int (μ := ν) dom).const_mul (m:ℝ)
  obtain ⟨z, fresh, price⟩ := exists_notMem_null_le_integral (left.add right) (area_null dom x)
  simp only [Pi.add_apply] at price
  rw [integral_add left right, integral_finsetSum _ ik, integral_const_mul] at price
  change (∑ i, K (x i) z) + (m:ℝ) * pot ν z ≤ cross x ν + (m:ℝ) * pairing ν ν at price
  refine ⟨z, fresh, ?_⟩
  unfold expected
  rw [raw_cons, cross_cons, Nat.cast_succ]
  linarith only [price]

/-- Exactly m new sites, with no diagonal collisions and the expected
off-diagonal factor m(m-1). -/
theorem fill [IsProbabilityMeasure ν] (dom : ν ≤ area n) (x : Fin k → Center)
    (hx : Function.Injective x) (m : ℕ) :
    ∃ y : Fin (k + m) → Center, Function.Injective y ∧ raw y ≤ expected x ν m ∧
      range x ⊆ range y := by
  induction m generalizing k with
  | zero => exact ⟨x,hx,by simp [expected],Subset.rfl⟩
  | succ m ih =>
    obtain ⟨z, hz, le⟩ := pick dom x m
    obtain ⟨y, hy, cost, retain⟩ :=
      ih (Fin.cons z x) (Fin.cons_injective_iff.mpr ⟨hz,hx⟩)
    rw [show k + m.succ = k+1+m by omega]
    refine ⟨y, hy, cost.trans le, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact retain ⟨i.succ, by simp⟩

theorem fill_config [IsProbabilityMeasure ν] (dom : ν ≤ area n) (x : Fin k → Center)
    (hx : Function.Injective x) {N : ℕ} (size : k + m = N) :
    ∃ y : Config N, Feasible y ∧ energy y ≤ expected x ν m ∧
      (∀ i, (x i).val ∈ range y) := by
  subst N
  obtain ⟨y, hy, cost, retain⟩ := fill dom x hx m
  refine ⟨fun i => (y i).val, ⟨fun i j eq => hy (Subtype.ext eq),
    fun i => (y i).property⟩, cost, ?_⟩
  intro i
  obtain ⟨j, hj⟩ := retain ⟨i,rfl⟩
  exact ⟨j, congrArg Subtype.val hj⟩

theorem uniform_pairing : pairing round round = 1 := by
  simp [pairing, shell]

/-- Unconditional finite-size consequence from the empty family. -/
theorem uniform_upper (N : ℕ) :
    ∃ y : Config N, Feasible y ∧ energy y ≤ (N:ℝ) * (N-1) := by
  have dom : round ≤ area 1 := by simp [area]
  obtain ⟨y,hy,cost,_⟩ := fill_config (m := N) dom (Fin.elim0 : Fin 0 → Center)
    (Function.injective_of_subsingleton _) (zero_add N)
  exact ⟨y,hy,by simpa [expected,uniform_pairing,cross,raw] using cost⟩

end Thomson.Competitor
