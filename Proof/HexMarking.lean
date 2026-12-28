module

public import Hexagon
public import LocalGap
public import Upper

@[expose] public section

/-!
# From an incident six-cycle to the full hexagon test

At a center whose incident edges are good, take six sites in cyclic order
with controlled radial and consecutive distances. The angle comparison and
the exclusion of short pairs at the center and its neighbors then rule out
any further site in the closed ball of radius 1.1 σ.
-/

noncomputable section
namespace Thomson.Marking

variable {n : ℕ}

/-- A local cycle has no assertion about *other* sites in the ball.
Reverse incidence is included because pair marks propagate outwards. -/
structure CycleAt (x : Config n) (η : ℝ) (mesh : Fin n → List (Fin n))
    (i : Fin n) (y : Fin 6 → Fin n) : Prop where
  inj : Function.Injective y
  other : ∀ j, y j ≠ i
  reverse : ∀ j, i ∈ mesh (y j)
  cyclic : Cyclic (x i) (x ∘ y)
  radial : ∀ j, |dist (x i) (x (y j)) - spacing n| ≤ η * spacing n
  consecutive : ∀ j,
    |dist (x (y j)) (x (y (j+1))) - spacing n| ≤ η * spacing n

/-- Normalized squared-chord comparison for an alleged further site.
The inputs to this comparison are the cycle and the two radial bounds. -/
def AngularComparison (x : Config n) (η : ℝ) : Prop :=
  ∀ (i : Fin n) (y : Fin 6 → Fin n) (k : Fin n),
    Cyclic (x i) (x ∘ y) →
    (∀ j, |dist (x i) (x (y j)) - spacing n| ≤ η * spacing n) →
    (∀ j, |dist (x (y j)) (x (y (j+1))) - spacing n| ≤ η * spacing n) →
    LocalGap.cutoff ≤ dist (x i) (x k) / spacing n →
    dist (x i) (x k) / spacing n ≤ 11/10 →
    ∃ j : Fin 6, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 3 * Real.pi / 16 ∧
      (dist (x (y j)) (x k) / spacing n)^2 ≤
        (dist (x i) (x k) / spacing n)^2 + (dist (x i) (x (y j)) / spacing n)^2 -
        2 * (dist (x i) (x k) / spacing n) * (dist (x i) (x (y j)) / spacing n) *
          Real.cos θ + 1/50

/-- The short pairs may be listed in either orientation. -/
def ListsShort (x : Config n) (pairs : List (Fin n × Fin n)) : Prop :=
  ∀ a b, a ≠ b → dist (x a) (x b) < 3 * h n → (a,b) ∈ pairs ∨ (b,a) ∈ pairs

theorem cutoff_times_spacing (n : ℕ) :
    LocalGap.cutoff * spacing n = 3 * h n := by
  change (3 / LocalGap.spacing) * (LocalGap.spacing * h n) = _
  rw [← mul_assoc, div_mul_cancel₀ _ LocalGap.spacing_pos.ne']

theorem positive_spacing (i : Fin n) : 0 < spacing n := by
  have hn : 0 < n := i.pos
  unfold spacing h
  positivity

variable {x : Config n} {η : ℝ} {mesh : Fin n → List (Fin n)}
  {pairs : List (Fin n × Fin n)} {i : Fin n} {y : Fin 6 → Fin n}

/-- A center free of pair marks and each of its reverse neighbors are
separated by at least 3 h from every distinct site. -/
theorem separated_of_clear (listed : ListsShort x pairs)
    (clear : ∀ p ∈ pairs, i ∉ pairMark mesh p)
    {a b : Fin n} (touch : i = a ∨ i ∈ mesh a) (ne : a ≠ b) :
    LocalGap.cutoff ≤ dist (x a) (x b) / spacing n := by
  rw [le_div_iff₀ (positive_spacing i), cutoff_times_spacing]
  by_contra! close
  rcases listed a b ne close with h₁ | h₂
  · exact clear (a,b) h₁ (List.mem_append.mpr (.inl (List.mem_cons.mpr touch)))
  · exact clear (b,a) h₂ (List.mem_append.mpr (.inr (List.mem_cons.mpr touch)))

/-- Concrete 1% radial bounds for the angle argument, in units of σ. -/
theorem CycleAt.radial_bounds (cycle : CycleAt x η mesh i y)
    (tol : η ≤ 1/100) (j : Fin 6) :
    99/100 ≤ dist (x i) (x (y j)) / spacing n ∧
    dist (x i) (x (y j)) / spacing n ≤ 101/100 := by
  have pos := positive_spacing i
  obtain ⟨lo, hi⟩ := abs_le.mp (cycle.radial j)
  have bound := mul_le_mul_of_nonneg_right tol pos.le
  rw [le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith

/-- Empty-ball conclusion for a full cycle. This checks both directions
of the ball condition, including sites exactly on its boundary. -/
theorem CycleAt.hexagon (cycle : CycleAt x η mesh i y) (tol : η ≤ 1/100)
    (comparison : AngularComparison x η) (listed : ListsShort x pairs)
    (clear : ∀ p ∈ pairs, i ∉ pairMark mesh p) : Hexagon x η i := by
  refine ⟨y, cycle.inj, cycle.cyclic, ?_, fun j => ⟨cycle.radial j, cycle.consecutive j⟩⟩
  intro k
  have pos := positive_spacing i
  constructor
  · rintro ⟨ne, near⟩
    by_contra outside
    have lo := separated_of_clear listed clear (a := i) (.inl rfl) (Ne.symm ne)
    have hi := (div_le_iff₀ pos).mpr near
    obtain ⟨j, θ, θlo, θhi, chord⟩ :=
      comparison i y k cycle.cyclic cycle.radial cycle.consecutive lo hi
    obtain ⟨elo, ehi⟩ := cycle.radial_bounds tol j
    have tooClose := LocalGap.strict_gap lo hi elo ehi θlo θhi chord
    have different : y j ≠ k := fun he => outside ⟨j, he⟩
    exact not_lt_of_ge (separated_of_clear listed clear (.inr (cycle.reverse j)) different)
      tooClose
  · rintro ⟨j, rfl⟩
    refine ⟨cycle.other j, (div_le_iff₀ pos).mp ?_⟩
    exact le_trans (cycle.radial_bounds tol j).2 (by norm_num)

/-- Good-edge control of incident cycles, plus the chord comparison and
short-pair completeness, imply the geometric premise of the counting lemma. -/
theorem passesOffMarksOfCycles {edges : List (Edge (Fin n))}
    {bad : Edge (Fin n) → Bool}
    (tol : η ≤ 1/100) (comparison : AngularComparison x η)
    (listed : ListsShort x pairs)
    (cycles : ∀ i, (∀ e ∈ edges, bad e = true → i ∉ corners e) →
      ∃ y, CycleAt x η mesh i y) :
    PassesOffMarks (List.finRange n) mesh edges bad pairs (failure (Hexagon x η)) := by
  intro i _ edgeClear pairClear
  obtain ⟨y, cycle⟩ := cycles i edgeClear
  have pass := cycle.hexagon tol comparison listed pairClear
  simp [failure, pass]

open LocalGap (proj SixRays)

/-- Tangent azimuth witnesses needed by LocalGap.angularComparison. The
lower separation of successive azimuths is part of this geometric input. -/
def RayData (x : Config n) (η : ℝ) : Prop :=
  ∀ (i : Fin n) (y : Fin 6 → Fin n) (k : Fin n),
    Cyclic (x i) (x ∘ y) →
    (∀ j, |dist (x i) (x (y j)) - spacing n| ≤ η * spacing n) →
    (∀ j, |dist (x (y j)) (x (y (j+1))) - spacing n| ≤ η * spacing n) →
    LocalGap.cutoff ≤ dist (x i) (x k) / spacing n →
    dist (x i) (x k) / spacing n ≤ 11/10 →
    ∃ (α : ℕ → ℝ) (φ : ℝ), SixRays α ∧ α 0 ≤ φ ∧ φ ≤ α 0 + 2 * Real.pi ∧
      ∀ j, inner ℝ (proj (x i) (x (y j))) (proj (x i) (x k)) =
        ‖proj (x i) (x (y j))‖ * ‖proj (x i) (x k)‖ * Real.cos (φ - α j.val)

theorem RayData.comparison (rays : RayData x η) (unit : ∀ i, ‖x i‖ = 1)
    (small : spacing n ≤ 1/10) (tol : η ≤ 1/100) : AngularComparison x η := by
  intro i y k cyc radial consecutive lo hi
  obtain ⟨α, φ, gaps, lower, upper, angles⟩ := rays i y k cyc radial consecutive lo hi
  have pos := positive_spacing i
  have near : ∀ j, dist (x i) (x (y j)) / spacing n ≤ 11/10 := by
    intro j
    rw [div_le_iff₀ pos]
    linarith only [(abs_le.mp (radial j)).2, mul_le_mul_of_nonneg_right tol pos.le, pos]
  exact LocalGap.angularComparison (y := x ∘ y) (unit i) (fun j => unit (y j))
    (unit k) pos small hi near gaps lower upper angles

/-- Absolute relative chord-length error. -/
def edgeError (x : Config n) (e : Edge (Fin n)) : ℝ :=
  |dist (x e.first) (x e.second) / spacing n - 1|

def anomalous (x : Config n) (τ : ℝ) (e : Edge (Fin n)) : Bool :=
  decide (τ ≤ edgeError x e)

/-- An alternative to assuming the local pass rule directly. The mesh and
the angle witnesses remain geometric hypotheses. The actual cost function
and the bad-edge test are now fixed by x, n and the threshold τ. -/
structure MeshData (x : Config n) (η : ℝ) (D : ℕ) (S P τ : ℝ) where
  edges : List (Edge (Fin n))
  mesh : Fin n → List (Fin n)
  shortPairs : List (Fin n × Fin n)
  degree : ∀ p ∈ shortPairs, (mesh p.1).length ≤ D ∧ (mesh p.2).length ≤ D
  positive : 0 < τ
  listed : ListsShort x shortPairs
  cycles : ∀ i, (∀ e ∈ edges, anomalous x τ e = true → i ∉ corners e) →
    ∃ y, CycleAt x η mesh i y
  edgeBudget : (edges.map (fun e => edgeError x e ^ 2)).sum ≤ S * Real.sqrt (n : ℝ)
  pairBudget : (shortPairs.length : ℝ) ≤ P * Real.sqrt (n : ℝ)

variable {D : ℕ} {S P τ : ℝ}

def MeshData.toInput (data : MeshData x η D S P τ) (comparison : AngularComparison x η)
    (tol : η ≤ 1/100) :
    Input (failure (Hexagon x η)) D S P (τ ^ 2) where
  edges := data.edges
  mesh := data.mesh
  shortPairs := data.shortPairs
  bad := anomalous x τ
  cost := fun e => edgeError x e ^ 2
  degree := data.degree
  localPass := passesOffMarksOfCycles tol comparison
    data.listed data.cycles
  positive := pow_pos data.positive _
  nonneg := fun _ _ => sq_nonneg _
  pays := fun _ _ bad => pow_le_pow_left₀ data.positive.le (of_decide_eq_true bad) _
  edgeBudget := data.edgeBudget
  pairBudget := data.pairBudget

theorem MeshData.bound (data : MeshData x η D S P τ) (comparison : AngularComparison x η)
    (tol : η ≤ 1/100) :
    (exceptions (Hexagon x η) : ℝ) ≤ rate D S P (τ ^ 2) * Real.sqrt (n : ℝ) :=
  (data.toInput comparison tol).bound

end Thomson.Marking
