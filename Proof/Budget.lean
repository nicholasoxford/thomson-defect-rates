module

public import Shell
public import Upper
public import Order
public import Existence

@[expose] public section

/-! The uniform exception threshold. No regularity or monotonicity of the
allowance is needed. Small sizes, including zero, do not affect any limit. -/

noncomputable section
namespace Thomson
open Filter Topology Real

/-- For each fixed small tolerance the constants in the finite marking
argument can be chosen independently of population and minimizer. -/
def MarkingEstimate : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ δ →
    ∃ (D : ℕ) (S P t : ℝ), ∀ᶠ n in atTop, ∀ x : Ground n,
      Nonempty (Marking.Input (failure (Hexagon x.val η)) D S P t)

def Upper : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : Ground n,
    (K n x η : ℝ) * h n ≤ C

theorem MarkingEstimate.upper (hm : MarkingEstimate) : Upper := by
  obtain ⟨δ, hδ, marking⟩ := hm
  intro η hη
  obtain ⟨D, S, P, t, data⟩ := marking (min η δ) (lt_min hη hδ) (min_le_right _ _)
  refine ⟨Marking.rate D S P t, ?_⟩
  filter_upwards [data, eventually_gt_atTop 0] with n witness hn
  intro x
  obtain ⟨mesh⟩ := witness x
  have le : (K n x η : ℝ) ≤ (K n x (min η δ) : ℝ) :=
    Nat.cast_le.mpr (K_antitone x (min_le_left _ _))
  unfold h
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact le.trans mesh.bound

/-- A schedule can tighten monotonically while respecting every sufficiently
late constraint, even if individual size budgets oscillate. -/
theorem diagonal (P : ℕ → ℕ → Prop) (hp : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, P (f n) n := by
  classical
  let Q (n k : ℕ) := ∀ m, n ≤ m → P k m
  let f (n : ℕ) := Nat.findGreatest (Q n) n
  have tails (k : ℕ) : ∀ᶠ n in atTop, Q n k := by
    obtain ⟨a, ha⟩ := eventually_atTop.mp (hp k)
    exact eventually_atTop.mpr ⟨a, fun _ hn _ hm => ha _ (hn.trans hm)⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n m le
    exact Nat.findGreatest_mono (P := Q n) (Q := Q m)
      (fun _ ok i hi => ok i (le.trans hi)) le
  · apply tendsto_atTop.mpr
    intro k
    filter_upwards [tails k, eventually_ge_atTop k] with n ok large
    exact Nat.le_findGreatest large ok
  · filter_upwards [tails 0] with n ok
    exact Nat.findGreatest_spec (Nat.zero_le n) ok n le_rfl

def Shrinks (η : ℕ → ℝ) : Prop :=
  (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0)

def Fits (η b : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x : Ground n, ∃ s : Finset (Fin n),
    (s.card : ℝ) ≤ b n ∧ ∀ i, i ∉ s → Hexagon x.val (η n) i

def VanishingFraction (η : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Ground n, (K n x (η n) : ℝ) / n < ε

theorem Lower.uniform (low : Lower) {η : ℕ → ℝ} (he : Shrinks η) (A : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Ground n, A < (K n x (η n) : ℝ) / √(n : ℝ) := by
  obtain ⟨δ, hδ, eventually⟩ := low A
  filter_upwards [eventually, he.2.eventually (gt_mem_nhds hδ)] with n lower small
  intro x
  rw [div_eq_mul_inv]
  exact (lower x).trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (K_antitone x small.le)) (by unfold h; positivity))

theorem Lower.necessary (low : Lower) {η b : ℕ → ℝ} (he : Shrinks η) (hf : Fits η b) :
    Tendsto (fun n => b n / √(n : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro A
  filter_upwards [low.uniform he A, (eventually_exempt_iff η b).mpr hf] with n large bound
  obtain ⟨x⟩ := ground_nonempty n
  exact (large x).le.trans (div_le_div_of_nonneg_right (bound x) (by positivity))


theorem Upper.sufficient (up : Upper) {b : ℕ → ℝ}
    (hb : Tendsto (fun n => b n / √(n : ℝ)) atTop atTop) :
    ∃ η, Shrinks η ∧ Antitone η ∧ Fits η b ∧ VanishingFraction η := by
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have tpos (k) : 0 < t k := by unfold t; positivity
  let P (k n : ℕ) := ∀ x : Ground n,
    (K n x (t k) : ℝ) ≤ b n ∧ (K n x (t k) : ℝ) / n < t k
  have hp : ∀ k, ∀ᶠ n in atTop, P k n := by
    intro k
    obtain ⟨C, count⟩ := up (t k) (tpos k)
    have frac : ∀ᶠ n in atTop, C * h n < t k :=
      (h_zero.const_mul C).eventually (gt_mem_nhds (by simpa using tpos k))
    filter_upwards [count, hb.eventually (eventually_ge_atTop C), frac,
      eventually_gt_atTop 0] with n bound budget small hn
    intro x
    constructor
    · apply (div_le_div_iff_of_pos_right (show 0 < √(n : ℝ) by positivity)).mp
      rw [div_eq_mul_inv]
      exact (bound x).trans budget
    · have eq : (K n x (t k) : ℝ) / n = (K n x (t k) : ℝ) * h n * h n := by
        rw [mul_assoc, h, ← mul_inv, Real.mul_self_sqrt (by positivity), div_eq_mul_inv]
      rw [eq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (bound x) (h_pos hn).le) small
  obtain ⟨f, mono, lim, valid⟩ := diagonal P hp
  have ht : Tendsto (t ∘ f) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp lim
  refine ⟨t ∘ f, ⟨fun _ => tpos _, ht⟩, ?_, ?_, ?_⟩
  · intro i j ij
    exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr (mono ij)) le_rfl)
  · apply (eventually_exempt_iff _ _).mp
    exact valid.mono (fun _ ok x => (ok x).1)
  · intro ε hε
    filter_upwards [valid, ht.eventually (gt_mem_nhds hε)] with n ok small
    exact fun x => (ok x).2.trans small

theorem threshold (low : Lower) (up : Upper) (b : ℕ → ℝ) :
    (∃ η, Shrinks η ∧ Fits η b) ↔ Tendsto (fun n => b n / √(n : ℝ)) atTop atTop := by
  constructor
  · rintro ⟨η, he, hf⟩
    exact low.necessary he hf
  · intro hb
    obtain ⟨η, he, _, hf, _⟩ := up.sufficient hb
    exact ⟨η, he, hf⟩


theorem fixed_tolerance (low : Lower) (up : Upper) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ δ →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : Ground n,
        √(n : ℝ) ≤ (K n x η : ℝ) ∧ (K n x η : ℝ) ≤ C * √(n : ℝ) := by
  obtain ⟨δ, hδ, lo⟩ := low 1
  refine ⟨δ, hδ, ?_⟩
  intro η he hle
  obtain ⟨C, hi⟩ := up η he
  refine ⟨C, ?_⟩
  filter_upwards [lo, hi, eventually_gt_atTop 0] with n lower upper hn
  intro x
  have hd : 0 < √(n : ℝ) := by positivity
  have h1 := lower x
  have h2 := upper x
  rw [h, ← div_eq_mul_inv, lt_div_iff₀ hd, one_mul] at h1
  rw [h, ← div_eq_mul_inv, div_le_iff₀ hd] at h2
  exact ⟨h1.le.trans (Nat.cast_le.mpr (K_antitone x hle)), h2⟩

end Thomson
