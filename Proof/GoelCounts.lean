module

public import GoelExact

@[expose] public section

/-!
# The actual number of failures of Goel's simultaneous test

The exceptional set is defined by failure of a single enumeration
that works in both metrics. Taking the maximum of two separate failure
counts would give no upper bound on this set.
-/
noncomputable section
namespace Thomson.Email
open Filter Topology Real Trade

variable {C₀ : ℝ}

/-- A simultaneous witness at any smaller tolerance passes the
radial chord test. No cyclic-order hypothesis is needed here. -/
theorem radial_le_simultaneous {n : ℕ} (x : Ground n) {ε t : ℝ}
    (pos : 0 ≤ t) (le : ε ≤ t) : R n x t ≤ (exceptionsFor n x ε).card := by
  rw [exceptionsFor,card_failedSites]
  exact exceptions_mono (fun _ h => h.radial pos le)

/-- A uniform lower bound up to one fixed small threshold for each M.
The tolerance may even be chosen separately for each minimizer. -/
theorem simultaneous_large (g : Geometry) (a : BudgetBound C₀) (M : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, ∀ x : Ground n, ∀ ε : ℝ, ε ≤ t →
      M < h n * ((exceptionsFor n x ε).card : ℝ) := by
  have I := g.counts a
  obtain ⟨c,τ,hc,ht,test⟩ := I.obstruction (max 1 M) (le_max_left _ _)
  let b (k : ℕ) := 1 / ((k:ℝ)+1)
  have lim : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim2 : Tendsto (fun k => (b k)^2 * C₀) atTop (𝓝 0) := by
    simpa using (lim.pow 2).mul_const C₀
  obtain ⟨k,sk,ck⟩ := ((lim.eventually (gt_mem_nhds (lt_min ht I.cap_pos))).and
    (lim2.eventually (gt_mem_nhds hc))).exists
  have hp : 0 < b k := by unfold b; positivity
  have small := sk.le.trans (min_le_right _ _)
  refine ⟨b k,hp,?_⟩
  filter_upwards [test (b k) hp (sk.le.trans (min_le_left _ _)),I.budget,I.scale]
    with n obst budget pos
  intro x ε le
  have dt : StrainCounts.D (errors n x) (b k) ≤ (exceptionsFor n x ε).card :=
    (radial_eq_tail x hp.le (by unfold cap at small; linarith)).le.trans
      (radial_le_simultaneous x hp.le le)
  have strict := StrainCounts.radial_lower pos hp small (budget x) ck (obst x)
  rw [mul_comm]
  exact (le_max_right 1 M).trans_lt ((div_lt_iff₀ pos).mp
    (strict.trans_le (Nat.cast_le.mpr dt)))

/-- For fixed small ε the same exceptional set has order √n. -/
theorem simultaneous_fixed (g : Geometry) (a : BudgetBound C₀) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ x : Ground n,
      1 < h n * ((exceptionsFor n x ε).card : ℝ) ∧
      h n * ((exceptionsFor n x ε).card : ℝ) ≤ B := by
  obtain ⟨u,hu,low⟩ := simultaneous_large g a 1
  obtain ⟨v,hv,high⟩ := both_fixed g a
  refine ⟨min u (min v (1/10)),lt_min hu (lt_min hv (by norm_num)),?_⟩
  intro ε hp top
  obtain ⟨hu',hv',strip⟩ := And.imp_right le_min_iff.mp (le_min_iff.mp top)
  obtain ⟨B,bound⟩ := high (ε/2) (half_pos hp) (by linarith only [hp,hv'])
  refine ⟨B,?_⟩
  filter_upwards [low,bound,loss_zero.eventually (ge_mem_nhds (half_pos hp)),
    Flux.small_eventually,eventually_gt_atTop 0] with n lo up sm hs hn
  intro x
  have le : ε/2 ≤ ε - loss n := by linarith only [show loss n ≤ ε/2 from sm]
  have cmp := transfer x ((half_pos hp).trans_le le) hs (by simpa using strip)
  rw [sub_add_cancel] at cmp
  have larger := (cmp.trans (K_antitone x le)).trans
    (le_max_left _ (geodesicCount n x (ε/2)))
  exact ⟨lo x ε hu',(mul_le_mul_of_nonneg_left (by exact_mod_cast larger) (h_pos hn).le).trans
    (up x).2⟩

/-- For every shrinking tolerance the simultaneous failure count
divided by √n diverges uniformly over all minimizers. -/
theorem simultaneous_vanish (g : Geometry) (a : BudgetBound C₀)
    (η : ℕ → ℝ) (shr : Shrinks η) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Ground n,
      M < h n * ((exceptionsFor n x (η n)).card : ℝ) := by
  obtain ⟨t,hp,low⟩ := simultaneous_large g a M
  filter_upwards [low,shr.2.eventually (ge_mem_nhds hp)] with n test small
  exact fun x => test x _ small

/-- The joint statement includes the separate cyclic tests, the
simultaneous test and the sharp criterion on admissible allowances. -/
def SimultaneousRates : Prop :=
  Claims Triangle.constant ∧
  (∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
    ∀ᶠ n in atTop, ∀ x : Ground n,
    1 < h n * (min (K n x ε) (geodesicCount n x ε) : ℝ) ∧
    h n * (max (K n x ε) (geodesicCount n x ε) : ℝ) ≤ B) ∧
  (∀ η, Shrinks η → ∀ M : ℝ, ∀ᶠ n in atTop, ∀ x : Ground n,
    M < h n * (min (K n x (η n)) (geodesicCount n x (η n)) : ℝ)) ∧
  (∀ (x : ∀ n, Ground n) (b : ℕ → ℝ),
    Admissible x b ↔ Tendsto (fun n => b n / √(n:ℝ)) atTop atTop) ∧
  (∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ → ∃ B : ℝ,
    ∀ᶠ n in atTop, ∀ x : Ground n,
    1 < h n * ((exceptionsFor n x ε).card : ℝ) ∧
    h n * ((exceptionsFor n x ε).card : ℝ) ≤ B) ∧
  (∀ η, Shrinks η → ∀ M : ℝ, ∀ᶠ n in atTop, ∀ x : Ground n,
    M < h n * ((exceptionsFor n x (η n)).card : ℝ))

theorem simultaneous (P : Deficit Triangle.constant)
    (kernels : ∀ᶠ n in atTop, Nonempty (Transfer P n))
    (cell : Competitor.Planar.Input Triangle.constant) (charts : Atlas cell)
    (field : DyadicGeo.FieldInput) : SimultaneousRates := by
  obtain ⟨claims,fix,van,criterion⟩ := combined P kernels cell charts field
  obtain ⟨_,_,cmp⟩ := comparison sphericalModes P kernels cell charts
  have g := DyadicGeo.geometry_of_field field
  exact ⟨claims,fix,van,criterion,simultaneous_fixed g cmp.budget,simultaneous_vanish g cmp.budget⟩

end Thomson.Email
