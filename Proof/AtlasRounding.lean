module

public import CellLaw
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Triangular periods and balanced edge primitives

Round to the nearest horizontal row first, then to the nearest point on that
row. For each edge interval the two targets may have different directions
and offsets. Choose the positive increment exactly when the current partial
sum is negative. A bound on each increment therefore also bounds all the
partial sums, independently of the number of intervals.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real

private def nearest (s a : ℝ) : ℤ := ⌊a / s + 1/2⌋

private theorem nearest_bound {s : ℝ} (hs : 0 < s) (a : ℝ) :
    |s * (nearest s a : ℝ) - a| ≤ s/2 := by
  have lo : (nearest s a : ℝ) - 1/2 ≤ a / s := by
    linarith only [show (nearest s a : ℝ) ≤ a / s + 1/2 from Int.floor_le _]
  have hi : a / s < (nearest s a : ℝ) + 1/2 := by
    linarith only [show a / s + 1/2 < (nearest s a : ℝ) + 1 from Int.lt_floor_add_one _]
  rw [le_div_iff₀ hs] at lo
  rw [div_lt_iff₀ hs] at hi
  exact abs_le.mpr ⟨by linarith only [hi], by linarith only [lo]⟩

def roundNode (h : ℝ) (a : Vec) : Index :=
  let s := h * √(2/√3)
  let n := nearest (s * √3 / 2) a.2
  (nearest s (a.1 - s * n / 2), n)

/-- The error in each physical coordinate is at most one mesh unit. -/
def Rounded (h : ℝ) (a : Vec) (i : Index) : Prop :=
  |h * (node i).1 - a.1| ≤ h ∧ |h * (node i).2 - a.2| ≤ h

theorem roundNode_spec {h : ℝ} (hh : 0 < h) (a : Vec) :
    Rounded h a (roundNode h a) := by
  let s := h * √(2/√3)
  let n := nearest (s * √3 / 2) a.2
  let m := nearest s (a.1 - s * n / 2)
  have lower : (1 : ℝ) ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have upper : √3 ≤ (2 : ℝ) := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have scale : √(2/√3) ≤ (2 : ℝ) := by
    apply (sqrt_le_left (by norm_num)).mpr
    rw [div_le_iff₀ (by positivity)]
    linarith only [lower]
  have sp : 0 < s := by unfold s; positivity
  have sb : s ≤ 2*h := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_left scale hh.le]
  have xpos : h * (node (m,n)).1 - a.1 = s * m - (a.1 - s * n / 2) := by
    simp only [node,site,s]
    ring
  have ypos : h * (node (m,n)).2 - a.2 = s * √3 / 2 * n - a.2 := by
    simp only [node,site,s]
    ring
  change Rounded h a (m,n)
  rw [Rounded,xpos,ypos]
  exact ⟨(nearest_bound sp _).trans (by linarith only [sb]),
    (nearest_bound (show 0 < s * √3 / 2 by positivity) _).trans
      (by linarith only [sb,mul_le_mul_of_nonneg_left upper sp.le])⟩

theorem exists_rounded {h : ℝ} (hh : 0 < h) (a : Vec) :
    ∃ i : Index, |h * (node i).1 - a.1| ≤ h ∧ |h * (node i).2 - a.2| ≤ h :=
  ⟨roundNode h a, roundNode_spec hh a⟩

/-- Endpoint at the left of interval j. The true candidate goes upwards. -/
def balanceValue (d : ℕ → Bool → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => balanceValue d j + d j (decide (balanceValue d j < 0))

def balanceSign (d : ℕ → Bool → ℝ) (j : ℕ) : Bool := decide (balanceValue d j < 0)

theorem balanceValue_succ (d : ℕ → Bool → ℝ) (j : ℕ) :
    balanceValue d (j+1) = balanceValue d j + d j (balanceSign d j) := by
  rw [balanceValue,balanceSign]

theorem balanceValue_sum (d : ℕ → Bool → ℝ) (k : ℕ) :
    balanceValue d k = ∑ j ∈ Finset.range k, d j (balanceSign d j) := by
  induction k with
  | zero => simp [balanceValue]
  | succ k ih => rw [Finset.sum_range_succ,balanceValue_succ,ih]

theorem balance_sum {d : ℕ → Bool → ℝ} {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (up : ∀ j < N, 0 ≤ d j true ∧ d j true ≤ B)
    (down : ∀ j < N, -B ≤ d j false ∧ d j false ≤ 0) :
    ∀ k ≤ N, |∑ j ∈ Finset.range k, d j (balanceSign d j)| ≤ B := by
  intro k hk
  rw [← balanceValue_sum]
  induction k with
  | zero => simpa only [balanceValue,abs_zero] using hB
  | succ k ih =>
    have old := abs_le.mp (ih (Nat.le_of_succ_le hk))
    rw [balanceValue_succ,abs_le]
    by_cases neg : balanceValue d k < 0
    · have e : balanceSign d k = true := by simp [balanceSign,neg]
      rw [e]
      have a := up k hk
      constructor <;> linarith only [a,old,neg]
    · have e : balanceSign d k = false := by simp [balanceSign,neg]
      rw [e]
      have a := down k hk
      constructor <;> linarith only [a,old,neg]

/-- Choose an actual lattice period on every interval. The sign and the
endpoint bound are both expressed in terms of the chosen periods. -/
theorem rounded_balance {h B : ℝ} {N : ℕ} (hh : 0 < h) (hB : 0 ≤ B)
    (target : ℕ → Bool → Vec) (inc : ℕ → Index → ℝ)
    (up : ∀ j < N, ∀ i, Rounded h (target j true) i → 0 ≤ inc j i ∧ inc j i ≤ B)
    (down : ∀ j < N, ∀ i, Rounded h (target j false) i → -B ≤ inc j i ∧ inc j i ≤ 0) :
    ∃ pick : ℕ → Index,
      (∀ j < N, Rounded h
        (target j (decide ((∑ l ∈ Finset.range j, inc l (pick l)) < 0))) (pick j)) ∧
      ∀ k ≤ N, |∑ j ∈ Finset.range k, inc j (pick j)| ≤ B := by
  let candidate := fun j b => roundNode h (target j b)
  let d := fun j b => inc j (candidate j b)
  refine ⟨fun j => candidate j (balanceSign d j), ?_, ?_⟩
  · intro j _
    change Rounded h (target j (decide ((∑ l ∈ Finset.range j, d l (balanceSign d l)) < 0)))
      (candidate j (balanceSign d j))
    rw [← balanceValue_sum]
    exact roundNode_spec hh _
  · exact balance_sum (d := d) hB
      (fun j hj => up j hj _ (roundNode_spec hh _))
      (fun j hj => down j hj _ (roundNode_spec hh _))

/-- Additive constants glue the chosen primitives without requiring the
last endpoint to vanish. The common values are the explicit prefix sums. -/
theorem primitive_constants {X : Type*} (f : ℕ → X → ℝ) (p : ℕ → X) :
    ∃ C : ℕ → ℝ, ∀ j,
      f j (p j) + C j = (∑ l ∈ Finset.range j, (f l (p (l+1)) - f l (p l))) ∧
      f j (p (j+1)) + C j = f (j+1) (p (j+1)) + C (j+1) := by
  let d := fun l => f l (p (l+1)) - f l (p l)
  refine ⟨fun j => (∑ l ∈ Finset.range j, d l) - f j (p j), fun j => ⟨?_,?_⟩⟩
  · exact add_sub_cancel _ _
  · simp only [Finset.sum_range_succ]
    unfold d
    ring

end Thomson.Competitor.Planar
