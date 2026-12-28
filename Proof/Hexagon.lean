module

public import Coulomb
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! Chord-distance tests with cyclic order in a tangent frame.
The radial test tolerates ties at the sixth distance. -/
noncomputable section
namespace Thomson
open Real

def h (n : ℕ) : ℝ := (√(n : ℝ))⁻¹

def spacing (n : ℕ) : ℝ := √(8 * π / √3) * h n

theorem spacing_nonneg (n : ℕ) : 0 ≤ spacing n := by
  unfold spacing h
  positivity

variable {n : ℕ}

def Cyclic (p : Point) (y : Fin 6 → Point) : Prop :=
  ∃ (u v : Point) (θ r z : Fin 6 → ℝ),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧ inner ℝ p u = 0 ∧ inner ℝ p v = 0 ∧
    StrictMono θ ∧ θ 5 < θ 0 + 2 * π ∧
    ∀ j, 0 < r j ∧ y j = z j • p + r j • (cos (θ j) • u + sin (θ j) • v)

def Radial (x : Config n) (η : ℝ) (i : Fin n) : Prop :=
  (∀ j, j ≠ i → (1 - η) * spacing n ≤ dist (x i) (x j)) ∧
  ∃ y : Fin 6 → Fin n, Function.Injective y ∧
    ∀ j, y j ≠ i ∧ dist (x i) (x (y j)) ≤ (1 + η) * spacing n

def Hexagon (x : Config n) (η : ℝ) (i : Fin n) : Prop :=
  ∃ y : Fin 6 → Fin n, Function.Injective y ∧ Cyclic (x i) (x ∘ y) ∧
    (∀ k, (k ≠ i ∧ dist (x i) (x k) ≤ (11 / 10) * spacing n) ↔ ∃ j, y j = k) ∧
    ∀ j, |dist (x i) (x (y j)) - spacing n| ≤ η * spacing n ∧
      |dist (x (y j)) (x (y (j + 1))) - spacing n| ≤ η * spacing n

theorem Hexagon.mono {x : Config n} {η ε : ℝ} {i : Fin n}
    (good : Hexagon x η i) (le : η ≤ ε) : Hexagon x ε i := by
  obtain ⟨y, hy, cyc, ball, lengths⟩ := good
  have tol := mul_le_mul_of_nonneg_right le (spacing_nonneg n)
  exact ⟨y, hy, cyc, ball, fun j => ⟨(lengths j).1.trans tol, (lengths j).2.trans tol⟩⟩

theorem Hexagon.radial {x : Config n} {η : ℝ} {i : Fin n}
    (good : Hexagon x η i) (pos : 0 ≤ η) : Radial x η i := by
  obtain ⟨y, hy, _, ball, lengths⟩ := good
  constructor
  · intro j ne
    by_cases close : dist (x i) (x j) ≤ (11 / 10) * spacing n
    · obtain ⟨k, rfl⟩ := (ball j).mp ⟨ne, close⟩
      linarith [(abs_le.mp (lengths k).1).1]
    · have le : 1 - η ≤ 11/10 := by linarith
      exact (mul_le_mul_of_nonneg_right le (spacing_nonneg n)).trans (le_of_not_ge close)
  · refine ⟨y, hy, fun j => ⟨((ball _).mpr ⟨j, rfl⟩).1, ?_⟩⟩
    linarith [(abs_le.mp (lengths j).1).2]

open Classical in
def failure (p : Fin n → Prop) (i : Fin n) : Bool := decide (¬ p i)

def exceptions (p : Fin n → Prop) : ℕ :=
  ((List.finRange n).filter (failure p)).length

theorem exceptions_mono {p q : Fin n → Prop} (hpq : ∀ i, p i → q i) :
    exceptions q ≤ exceptions p := by
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange n).sublist List.filter_sublist)
  intro j hj
  obtain ⟨mem, bad⟩ := List.mem_filter.mp hj
  refine List.mem_filter.mpr ⟨mem, ?_⟩
  simp only [failure, decide_eq_true_eq] at bad ⊢
  exact fun good => bad (hpq _ good)

def K (n : ℕ) (x : Ground n) (η : ℝ) : ℕ := exceptions (Hexagon x.val η)
def R (n : ℕ) (x : Ground n) (η : ℝ) : ℕ := exceptions (Radial x.val η)

theorem radial_le_hex (x : Ground n) {η : ℝ} (pos : 0 ≤ η) : R n x η ≤ K n x η :=
  exceptions_mono (fun _ g => g.radial pos)

theorem K_antitone (x : Ground n) : Antitone (K n x) :=
  fun _ _ le => exceptions_mono (fun _ g => g.mono le)

theorem K_le_size (x : Ground n) (η : ℝ) : K n x η ≤ n := by
  unfold K exceptions
  exact (List.length_filter_le _ _).trans (by simp)

end Thomson
