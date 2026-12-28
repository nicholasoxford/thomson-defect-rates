module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# From capped squared errors to failure counts

The tail bound is unconditional. The geometric comparisons, uniform cost
budget and analytic obstruction used below are explicit hypotheses.
In the intended application the scale h is the reciprocal square root
of the population. No rate for the analytic constants in M is required.
-/

noncomputable section
namespace StrainCounts
open Filter Topology

section Finite

variable {n : ℕ} {e : Fin n → ℝ} {H : ℝ → ℕ} {t δ η B h C₀ M c : ℝ}

def C (e : Fin n → ℝ) (δ : ℝ) : ℝ := ∑ i, (min (e i) δ)^2

def D (e : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun i => t < e i).card

theorem count_antitone (e : Fin n → ℝ) : Antitone (D e) := by
  intro s t h
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ht => h.trans_lt ht)

theorem cost_mono (e : Fin n → ℝ) (ht : 0 ≤ t) (cap : t ≤ δ) : C e t ≤ C e δ := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : e i ≤ t
  · rw [min_eq_left hi, min_eq_left (hi.trans cap)]
  · exact pow_le_pow_left₀ (le_min (ht.trans (le_of_not_ge hi)) ht)
      (min_le_min_left _ cap) 2

/-- Each site counted in the strict tail pays at least the squared threshold,
including when the cap equals the threshold. -/
theorem tail (e : Fin n → ℝ) (ht : 0 < t) (cap : t ≤ δ) :
    t^2 * (D e t : ℝ) ≤ C e δ := by
  let s := Finset.univ.filter fun i => t < e i
  calc
    t^2 * (D e t : ℝ) = ∑ _i ∈ s, t^2 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ ≤ ∑ i ∈ s, (min (e i) δ)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ ht.le (le_min (Finset.mem_filter.mp hi).2.le cap) 2
    _ ≤ C e δ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

theorem hex_upper (hb : 0 < B) (hη : 0 < η) (cap : η/B ≤ δ)
    (compare : H η ≤ 7 * D e (η/B)) :
    (H η : ℝ) ≤ 7 * B^2 * C e δ / η^2 := by
  have cmp : (H η : ℝ) ≤ 7 * (D e (η/B) : ℝ) := by exact_mod_cast compare
  apply cmp.trans
  rw [le_div_iff₀ (sq_pos_of_pos hη)]
  calc
    _ = 7 * B^2 * ((η/B)^2 * (D e (η/B) : ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (tail e (div_pos hη hb) cap) (by positivity)

/-- A normalized cost budget and a lower cost forced by a hypothetical
small tail give a contradiction. The analytic implication is an input. -/
theorem radial_lower (hh : 0 < h) (ht : 0 < t) (cap : t ≤ δ)
    (budget : h * C e δ ≤ C₀) (small : t^2 * C₀ < c)
    (obstruction : (D e t : ℝ) ≤ M/h → c ≤ h * t^2 * C e t) :
    M/h < (D e t : ℝ) := by
  by_contra! low
  apply small.not_ge
  calc
    c ≤ h * t^2 * C e t := obstruction low
    _ = t^2 * (h * C e t) := by ring
    _ ≤ t^2 * C₀ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (cost_mono e ht.le cap) hh.le).trans budget) (sq_nonneg _)

/-- A single test at t suffices for all smaller positive tolerances.
Monotonicity follows directly for D, so H need only dominate D at η. -/
theorem hex_lower (hh : 0 < h) (ht : 0 < t) (cap : t ≤ δ)
    (budget : h * C e δ ≤ C₀) (small : t^2 * C₀ < c)
    (obstruction : (D e t : ℝ) ≤ M/h → c ≤ h * t^2 * C e t)
    (le : η ≤ t) (compare : D e η ≤ H η) :
    M/h < (H η : ℝ) :=
  (radial_lower hh ht cap budget small obstruction).trans_le
    (Nat.cast_le.mpr ((count_antitone e le).trans compare))

end Finite

section Uniform

variable {X : ℕ → Type*} {h : ℕ → ℝ}
  {e : ∀ n, X n → Fin n → ℝ} {H : ∀ n, X n → ℝ → ℕ} {δ C₀ B : ℝ}

/-- X n indexes the allowed configurations. Both the starting population
and the geometric upper comparison may depend on a fixed tolerance.
The analytic obstruction is required for each fixed M and then each
fixed sufficiently small t. No moving-tolerance estimate is assumed. -/
structure Inputs (h : ℕ → ℝ) (e : ∀ n, X n → Fin n → ℝ)
    (H : ∀ n, X n → ℝ → ℕ) (δ C₀ B : ℝ) : Prop where
  cap_pos : 0 < δ
  factor_pos : 0 < B
  scale : ∀ᶠ n in atTop, 0 < h n
  budget : ∀ᶠ n in atTop, ∀ x, h n * C (e n x) δ ≤ C₀
  dominates : ∀ᶠ n in atTop, ∀ x η, 0 < η → η ≤ δ → D (e n x) η ≤ H n x η
  compare : ∀ η, 0 < η → η/B ≤ δ →
    ∀ᶠ n in atTop, ∀ x, H n x η ≤ 7 * D (e n x) (η/B)
  obstruction : ∀ M : ℝ, 1 ≤ M → ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧
    ∀ t : ℝ, 0 < t → t ≤ τ → ∀ᶠ n in atTop, ∀ x,
      (D (e n x) t : ℝ) ≤ M / h n → c ≤ h n * t^2 * C (e n x) t

theorem Inputs.fixed_upper (I : Inputs h e H δ C₀ B)
    {η : ℝ} (hη : 0 < η) (cap : η/B ≤ δ) :
    ∀ᶠ n in atTop, ∀ x, h n * (H n x η : ℝ) ≤ 7 * B^2 * C₀ / η^2 := by
  filter_upwards [I.scale, I.budget, I.compare η hη cap] with n hn budget cmp
  intro x
  calc
    _ ≤ h n * (7 * B^2 * C (e n x) δ / η^2) := mul_le_mul_of_nonneg_left
        (hex_upper (H := H n x) I.factor_pos hη cap (cmp x)) hn.le
    _ = 7 * B^2 * (h n * C (e n x) δ) / η^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (budget x) (by positivity)) (sq_nonneg _)

/-- The threshold t and the starting size can both depend on M.
After that size every smaller positive tolerance works simultaneously. -/
theorem Inputs.uniform (I : Inputs h e H δ C₀ B) (M : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, ∀ x η, 0 < η → η ≤ t →
      M < h n * (H n x η : ℝ) := by
  obtain ⟨c, τ, hc, hτ, test⟩ := I.obstruction (max 1 M) (le_max_left _ _)
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)
  have lim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have small : Tendsto (fun k => (a k)^2 * C₀) atTop (𝓝 0) := by
    simpa using (lim.pow 2).mul_const C₀
  obtain ⟨k, sk, ck⟩ := ((lim.eventually (gt_mem_nhds (lt_min hτ I.cap_pos))).and
    (small.eventually (gt_mem_nhds hc))).exists
  have hk : 0 < a k := by unfold a; positivity
  obtain ⟨kt, kd⟩ := lt_min_iff.mp sk
  refine ⟨a k, hk, ?_⟩
  filter_upwards [I.scale, I.budget, I.dominates, test (a k) hk kt.le] with n hn cost dom step
  intro x η hη le
  have bound := hex_lower (H := H n x) hn hk kd.le (cost x) ck (step x) le
    (dom x η hη (le.trans kd.le))
  rw [mul_comm]
  exact (le_max_right 1 M).trans_lt ((div_lt_iff₀ hn).mp bound)

theorem Inputs.grows (I : Inputs h e H δ C₀ B) (x : ∀ n, X n)
    {η : ℕ → ℝ} (pos : ∀ n, 0 < η n) (lim : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => h n * (H n (x n) (η n) : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨t, ht, result⟩ := I.uniform M
  filter_upwards [result, lim.eventually (gt_mem_nhds ht)] with n lower small
  exact (lower (x n) _ (pos n) small.le).le

/-- A nonincreasing tolerance schedule is obtained from fixed-tolerance
estimates even when the allowance oscillates. -/
theorem Inputs.sufficient (I : Inputs h e H δ C₀ B) {b : ℕ → ℝ}
    (lim : Tendsto (fun n => h n * b n) atTop atTop) :
    ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧ Antitone η ∧
      ∀ᶠ n in atTop, ∀ x, (H n x (η n) : ℝ) ≤ b n := by
  classical
  let a (k : ℕ) := δ * B * (1 / ((k:ℝ)+1))
  have hd := I.cap_pos
  have hb := I.factor_pos
  have pos (k) : 0 < a k := by unfold a; positivity
  have cap (k) : a k / B ≤ δ := by
    rw [div_le_iff₀ hb]
    unfold a
    exact mul_le_of_le_one_right (by positivity)
      ((one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (show 1 ≤ (k:ℝ)+1 by simp)).trans_eq (by norm_num))
  let P (k n : ℕ) := ∀ x, (H n x (a k) : ℝ) ≤ b n
  have eventual (k) : ∀ᶠ n in atTop, P k n := by
    filter_upwards [I.scale, I.fixed_upper (pos k) (cap k),
      lim.eventually (eventually_ge_atTop (7 * B^2 * C₀ / a k ^ 2))] with n hn hi lo
    exact fun x => (mul_le_mul_iff_right₀ hn).mp ((hi x).trans lo)
  let Q (n k : ℕ) := ∀ m, n ≤ m → P k m
  let f (n : ℕ) := Nat.findGreatest (Q n) n
  have tail_ok (k : ℕ) : ∀ᶠ n in atTop, Q n k := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventual k)
    exact eventually_atTop.mpr ⟨N, fun _ hn _ hm => hN _ (hn.trans hm)⟩
  have mono : Monotone f := by
    intro i j le
    exact Nat.findGreatest_mono (P := Q i) (Q := Q j)
      (fun _ good n hn => good n (le.trans hn)) le
  have diverges : Tendsto f atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [tail_ok k, eventually_ge_atTop k] with n ok large
    exact Nat.le_findGreatest large ok
  have zero : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ*B)
  refine ⟨a ∘ f, fun _ => pos _, zero.comp diverges, ?_, ?_⟩
  · intro i j le
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr (mono le)) le_rfl)) (by positivity)
  · filter_upwards [tail_ok 0] with n ok
    exact Nat.findGreatest_spec (Nat.zero_le n) ok n le_rfl

/-- The uniform shrinking-tolerance budget criterion. The forward direction
uses an actual family of configurations to exclude vacuity. -/
theorem Inputs.threshold (I : Inputs h e H δ C₀ B) (x : ∀ n, X n) (b : ℕ → ℝ) :
    (∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ y, (H n y (η n) : ℝ) ≤ b n) ↔
    Tendsto (fun n => h n * b n) atTop atTop := by
  constructor
  · rintro ⟨η, pos, lim, fit⟩
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [I.scale, fit, (I.grows x pos lim).eventually (eventually_ge_atTop M)]
      with n hn bound lower
    exact lower.trans (mul_le_mul_of_nonneg_left (bound (x n)) hn.le)
  · intro lim
    obtain ⟨η, pos, zero, _, fit⟩ := I.sufficient lim
    exact ⟨η, pos, zero, fit⟩

end Uniform
end StrainCounts
