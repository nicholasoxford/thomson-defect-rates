module

public import Cumulative
public import Existence
public import StrainBridge
public import StrainSum

@[expose] public section

/-!
# The two outstanding estimates on actual Coulomb ground states

The geometry input is a family of shell inequalities. The energy input
compares a capped sum of squared six-neighbor errors with an energy
remainder. Both are hypotheses. No assertion of their truth is used.
-/
noncomputable section
namespace Thomson.Trade
open Filter Topology StrainCounts StrainBridge

def errors (n : ℕ) (x : Ground n) : Fin n → ℝ := Cumulative.error x.val

def cap : ℝ := 1/200000
def cost (n : ℕ) (x : Ground n) : ℝ := C (errors n x) cap

def Geometry : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ c A L w τ : ℝ,
    0 < c ∧ 0 < A ∧ 0 < L ∧ 0 < w ∧ 0 < τ ∧
    ∀ᶠ n in atTop, ∀ (x : Ground n) (t : ℝ), 0 < t → t ≤ τ →
      (D (errors n x) t : ℝ) ≤ M / h n →
      ∀ j, StrainProduct.radius (L*h n) j < 2*w →
        StrainProduct.Shell (h n) t (C (errors n x) t)
          (D (errors n x) t : ℝ) c A (L*h n) j

theorem scale_eq {n : ℕ} (hn : 0 < n) : (h n)^2 * (n:ℝ) = 1 := by
  rw [h, inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem Geometry.shell (g : Geometry) : UniformShell h errors := by
  refine ⟨h_zero, (eventually_gt_atTop 0).mono (fun _ hn => h_pos hn),
    (eventually_gt_atTop 0).mono (fun _ hn => scale_eq hn),
    Eventually.of_forall (fun _ x i => Cumulative.error_nonneg x.val i), ?_⟩
  intro M hm
  obtain ⟨c,A,L,w,τ,hc,ha,hl,hw,ht,event⟩ := g M hm
  have hp := StrainProduct.coefficient_pos hc ha (show 0 ≤ M by linarith)
  refine ⟨StrainProduct.coefficient c A M / 8,L,w,τ,by positivity,hl,hw,ht,?_⟩
  filter_upwards [event, eventually_gt_atTop 0,
    h_zero.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n ev hn hs
  intro x t pos small low
  have sp : 0 ≤ C (errors n x) t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact StrainProduct.estimate_of_shells (h_pos hn) hs pos.le sp
    (by positivity) low hc ha hl (ev x t pos small low)

def remainder (T : ℝ) (n : ℕ) (x : Ground n) :=
  energy x.val - (n:ℝ)^2 + T * (n:ℝ) * Real.sqrt n

structure Comparison (T D₀ G : ℝ) : Prop where
  positive : 0 < D₀
  upper : ∀ᶠ n in atTop, ∀ x, remainder T n x ≤ G*(n:ℝ)
  penalty : ∀ᶠ n in atTop, ∀ x, cost n x ≤ D₀ * (1 + h n * remainder T n x)

variable {T D₀ G : ℝ}
theorem Comparison.budget (a : Comparison T D₀ G) :
    ∀ᶠ n in atTop, ∀ x, h n * C (errors n x) cap ≤ D₀*(1+G) := by
  filter_upwards [a.upper,a.penalty,eventually_gt_atTop 0,
    h_zero.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n u p hn hs
  intro x
  change h n * cost n x ≤ _
  calc
    _ ≤ h n * (D₀ * (1 + h n * remainder T n x)) :=
      mul_le_mul_of_nonneg_left (p x) (h_pos hn).le
    _ = D₀ * (h n + h n ^ 2 * remainder T n x) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ a.positive.le
      apply add_le_add hs
      calc
        _ ≤ h n ^ 2 * (G * (n:ℝ)) := mul_le_mul_of_nonneg_left (u x) (sq_nonneg _)
        _ = G := by linear_combination G * scale_eq hn


/-- Positive linear lower bound using the penalty alone, without the competitor. -/
theorem Geometry.linear_lower (g : Geometry) (hd : 0 < D₀)
    (penalty : ∀ᶠ n in atTop, ∀ x, cost n x ≤ D₀ * (1 + h n * remainder T n x)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ (n : ℕ) in atTop, ∀ x, b*(n:ℝ) ≤ remainder T n x := by
  obtain ⟨c,hc,ev⟩ := g.shell.lower_cost (show 0 < cap by unfold cap; norm_num)
  let b := c/(2*D₀)
  have bp : 0 < b := by unfold b; positivity
  have eq : c = D₀*(b+b) := by unfold b; field_simp; ring
  refine ⟨b,bp,?_⟩
  filter_upwards [penalty, ev, eventually_gt_atTop 0,
    h_zero.eventually (ge_mem_nhds bp)] with n p lower hn small
  intro x
  have bnd : D₀ * (b+b) ≤ D₀*(h n + h n ^ 2 * remainder T n x) := by
    rw [←eq]
    calc
      _ ≤ h n * cost n x := lower x
      _ ≤ h n * (D₀ * (1 + h n * remainder T n x)) :=
        mul_le_mul_of_nonneg_left (p x) (h_pos hn).le
      _ = _ := by ring
  have x1 : b+b ≤ h n + h n ^ 2 * remainder T n x :=
    (mul_le_mul_iff_right₀ hd).mp bnd
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (h_pos hn))).mp
  calc
    _ = b := by linear_combination b * scale_eq hn
    _ ≤ _ := by linarith only [x1,small]

theorem Geometry.linear (g : Geometry) (a : Comparison T D₀ G) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ (n : ℕ) in atTop, ∀ x, b*(n:ℝ) ≤ remainder T n x ∧
      remainder T n x ≤ G*(n:ℝ) := by
  obtain ⟨b,hb,ev⟩ := g.linear_lower a.positive a.penalty
  refine ⟨b,hb,?_⟩
  filter_upwards [ev,a.upper] with n low high
  exact fun x => ⟨low x, high x⟩

end Thomson.Trade
