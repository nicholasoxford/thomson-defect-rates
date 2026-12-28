module

public import Budget

@[expose] public section

/-! The common-neighbor test for chord and intrinsic distances.
An enumeration must have the twelve prescribed lengths in both metrics.
It need not come with an independently certified tangent-plane order.
The metric arguments can be instantiated without importing any external proof. -/

noncomputable section
namespace Thomson
open Filter Topology Real

abbrev ExtendedDistance := Point → Point → ENNReal

def chord : ExtendedDistance := fun p q => ENNReal.ofReal ‖p-q‖

def publishedSpacing (n : ℕ) := √(8 * π / (√3 * (n : ℝ)))

theorem spacing_eq (n : ℕ) : publishedSpacing n = spacing n := by
  unfold publishedSpacing spacing h
  rw [← div_div, Real.sqrt_div (by positivity), div_eq_mul_inv]

variable {n : ℕ}

def metricTest (ρ : ExtendedDistance) (x : Config n) (σ ε : ℝ)
    (i : Fin n) (y : Fin 6 → Fin n) : Prop :=
  (∀ j, ρ (x i) (x j) ≤ ENNReal.ofReal (11/10*σ) ↔ j = i ∨ ∃ k, j = y k) ∧
  (∀ k, ρ (x i) (x (y k)) ∈
    Set.Icc (ENNReal.ofReal ((1-ε)*σ)) (ENNReal.ofReal ((1+ε)*σ))) ∧
  ∀ k, ρ (x (y k)) (x (y (k+1))) ∈
    Set.Icc (ENNReal.ofReal ((1-ε)*σ)) (ENNReal.ofReal ((1+ε)*σ))

def both (intrinsic : ExtendedDistance) (x : Config n) (ε : ℝ) (i : Fin n) : Prop :=
  ∃ y : Fin 6 → Fin n, Function.Injective y ∧ (∀ k, y k ≠ i) ∧
    ∀ ρ ∈ ({intrinsic, chord} : Set ExtendedDistance),
      metricTest ρ x (publishedSpacing n) ε i y

theorem chord_eq (p q : Point) : chord p q = ENNReal.ofReal (dist p q) := by
  rw [chord, dist_eq_norm]

/-- The chord component alone implies the radial test. Any larger nonnegative
tolerance works, including when the original real error parameter is zero. -/
theorem both.radial {g : ExtendedDistance} {x : Config n} {ε δ : ℝ} {i : Fin n}
    (pass : both g x ε i) (hd : 0 ≤ δ) (hle : ε ≤ δ) : Radial x δ i := by
  obtain ⟨y, inj, ne, tests⟩ := pass
  have hc := tests chord (by simp)
  rw [spacing_eq] at hc
  obtain ⟨ball, radial, _⟩ := hc
  have hs := spacing_nonneg n
  have hupper : 0 ≤ (1+δ)*spacing n := by positivity
  constructor
  · intro j hj
    by_cases near : dist (x i) (x j) ≤ 11/10 * spacing n
    · have hb := (ball j).mp (by rw [chord_eq]; exact ENNReal.ofReal_le_ofReal near)
      obtain ⟨k, rfl⟩ := hb.resolve_left hj
      have hk := (radial k).1
      rw [chord_eq] at hk
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) hs).trans
        ((ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hk)
    · exact (mul_le_mul_of_nonneg_right (by linarith : 1-δ ≤ 11/10) hs).trans (le_of_not_ge near)
  · refine ⟨y, inj, fun k => ⟨ne k, ?_⟩⟩
    have hk := (radial k).2
    rw [chord_eq] at hk
    exact (ENNReal.ofReal_le_ofReal_iff hupper).mp
      (hk.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hs)))


def RadialGrows : Prop :=
  ∀ η : ℕ → ℝ, Shrinks η → ∀ M : ℝ,
    ∀ᶠ n in atTop, ∀ x : Ground n, M < (R n x (η n) : ℝ) / √(n : ℝ)

def FitsBoth (g : ExtendedDistance) (η b : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x : Ground n, ∃ s : Finset (Fin n),
    (s.card : ℝ) ≤ b n ∧ ∀ i, i ∉ s → both g x.val (η n) i

theorem larger_tolerance {ε : ℕ → ℝ} (lim : Tendsto ε atTop (𝓝 0)) :
    ∃ η, Shrinks η ∧ ∀ n, ε n ≤ η n := by
  refine ⟨fun n => |ε n| + 1 / ((n : ℝ) + 1), ⟨fun _ => by positivity, ?_⟩, ?_⟩
  · simpa using (lim.abs.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  · intro n
    exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))

theorem radial_exempt {ε δ : ℝ} (hd : 0 ≤ δ) (hle : ε ≤ δ)
    {x : Ground n} {g : ExtendedDistance} {s : Finset (Fin n)}
    (pass : ∀ i, i ∉ s → both g x.val ε i) :
    R n x δ ≤ s.card :=
  exempt_iff.mpr ⟨s, le_rfl, fun i hi => (pass i hi).radial hd hle⟩

/-- The exempt set can depend on the configuration. No assumption is made
on the sign of ε or on the second distance. -/
theorem RadialGrows.exempt (growth : RadialGrows) {ε : ℕ → ℝ}
    (lim : Tendsto ε atTop (𝓝 0)) (x : ∀ n, Ground n) (s : ∀ n, Finset (Fin n))
    {g : ExtendedDistance}
    (pass : ∀ᶠ n in atTop, ∀ i, i ∉ s n → both g (x n).val (ε n) i) :
    Tendsto (fun n => ((s n).card : ℝ) / √(n : ℝ)) atTop atTop := by
  obtain ⟨η, he, larger⟩ := larger_tolerance lim
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [growth η he M, pass] with n bound good
  have le := radial_exempt (x := x n) (he.1 n).le (larger n) good
  exact (bound (x n)).le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by positivity))

theorem RadialGrows.necessary (growth : RadialGrows) {g : ExtendedDistance}
    {ε b : ℕ → ℝ} (lim : Tendsto ε atTop (𝓝 0)) (fits : FitsBoth g ε b) :
    Tendsto (fun n => b n / √(n : ℝ)) atTop atTop := by
  obtain ⟨η, he, larger⟩ := larger_tolerance lim
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [growth η he M, fits] with n bound good
  obtain ⟨x⟩ := ground_nonempty n
  obtain ⟨s, le, pass⟩ := good x
  have size := radial_exempt (x := x) (he.1 n).le (larger n) pass
  exact (bound x).le.trans (div_le_div_of_nonneg_right
    ((Nat.cast_le.mpr size).trans le) (by positivity))

end Thomson
