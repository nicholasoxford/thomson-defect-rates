module

public import StrainGround
public import StrainHex

@[expose] public section

/-!
# The count statements for the actual Thomson minimizers

The only two analytic inputs here are Geometry and the cost budget.
The cost budget, in turn, follows from Comparison.
-/
noncomputable section
namespace Thomson.Trade
open Filter Topology StrainCounts

variable {C₀ T D₀ G : ℝ}

def BudgetBound (C₀ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x, h n * cost n x ≤ C₀

theorem Geometry.counts (g : Geometry) (a : BudgetBound C₀) :
    Inputs h errors K cap C₀ 256 := by
  apply g.shell.inputs (by unfold cap; norm_num) (by norm_num) a
  · exact Eventually.of_forall fun _ x _ ht lim => tail_le_hex x ht lim
  · exact hex_compare

theorem Geometry.shrinking (g : Geometry) (a : BudgetBound C₀)
    (x : ∀ n, Ground n) {η : ℕ → ℝ} (hp : ∀ n, 0 < η n)
    (hz : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => h n * (K n (x n) (η n) : ℝ)) atTop atTop :=
  (g.counts a).grows x hp hz

theorem Geometry.fixed (g : Geometry) (a : BudgetBound C₀) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → η ≤ τ →
      ∀ᶠ n in atTop, ∀ x, 1 < h n * (K n x η : ℝ) ∧
        h n * (K n x η : ℝ) ≤ 7 * 256^2 * C₀ / η^2 := by
  have I := g.counts a
  obtain ⟨t,ht,ev⟩ := I.uniform 1
  refine ⟨min t cap, lt_min ht I.cap_pos, ?_⟩
  intro η hp lim
  have hi : η/256 ≤ cap := by linarith only [lim.trans (min_le_right _ _),I.cap_pos]
  filter_upwards [ev,I.fixed_upper hp hi] with n lo high
  exact fun x => ⟨lo x η hp (lim.trans (min_le_left _ _)), high x⟩

theorem Geometry.threshold (g : Geometry) (a : BudgetBound C₀) (b : ℕ → ℝ) :
    (∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, (K n x (η n) : ℝ) ≤ b n) ↔
      Tendsto (fun n => h n * b n) atTop atTop :=
  (g.counts a).threshold (fun n => Classical.choice (ground_nonempty n)) b

/-- The two energy inputs and the geometric estimate together imply all three
claimed rates. T is a parameter. No numerical interpolation theorem is assumed
globally and this implication does not itself establish the hypotheses. -/
theorem results (g : Geometry) (a : Comparison T D₀ G) :
    (∃ b : ℝ, 0 < b ∧ ∀ᶠ (n : ℕ) in atTop, ∀ x, b*(n:ℝ) ≤ remainder T n x ∧
      remainder T n x ≤ G*(n:ℝ)) ∧
    (∃ τ : ℝ, 0 < τ ∧ ∀ η : ℝ, 0 < η → η ≤ τ →
      ∀ᶠ n in atTop, ∀ x, 1 < h n * (K n x η : ℝ) ∧
        h n * (K n x η : ℝ) ≤ 7 * 256^2 * (D₀*(1+G)) / η^2) ∧
    (∀ (x : ∀ n, Ground n) (η : ℕ → ℝ), (∀ n, 0 < η n) →
      Tendsto η atTop (𝓝 0) →
      Tendsto (fun n => h n * (K n (x n) (η n) : ℝ)) atTop atTop) :=
  ⟨g.linear a, g.fixed (C₀ := D₀*(1+G)) a.budget,
    fun x _ hp hz => g.shrinking (C₀ := D₀*(1+G)) a.budget x hp hz⟩

end Thomson.Trade
