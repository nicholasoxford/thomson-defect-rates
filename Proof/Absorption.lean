module

public import Shell

@[expose] public section

/-!
# Removing the nonlinear term on page 7

The input is the inequality for the sum of the linear and quadratic
contributions. All losses in the absorption step are explicit.
-/

noncomputable section
namespace Thomson
open Filter Topology Real

/-- The inequality preceding (7), with uniform constants. As in ShellEstimate,
the starting size of the population may depend on the chosen dyadic multiplier. -/
def QuadraticEstimate : Prop :=
  ∃ c C c₅ H δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₅ ∧ c₅ ≤ 1 ∧ 0 < H ∧ 0 < δ ∧
    ∀ j : ℕ, ∀ᶠ n in atTop, ∀ (x : Ground n) (η : ℝ), 0 < η → η ≤ δ →
      let r : ℝ := R n x η
      let d := excess r (h n)
      let α := c₅ / d
      let X := shellError r (h n) η (dilation H j * h n)
      d * h n ≤ δ →
      c * α^2 ≤ C * (√α * X + α * X^2)

/-- On the small branch √α X ≤ 1 the square is bounded by the linear term.
On the other branch the conclusion follows directly from α ≤ 1. -/
theorem quadratic_absorb {c C α X : ℝ} (hC : 0 < C)
    (ha : 0 < α) (ha' : α ≤ 1) (hX : 0 ≤ X)
    (h : c * α^2 ≤ C * (√α * X + α * X^2)) :
    min 1 (c / (2*C)) * α * √α ≤ X := by
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr ha)).mp
  rw [show √α * (min 1 (c / (2*C)) * α * √α) =
      min 1 (c / (2*C)) * α^2 by
        rw [← mul_assoc, mul_comm (√α), mul_assoc, Real.mul_self_sqrt ha.le]
        ring]
  rcases le_total (√α * X) 1 with hy | hy
  · have hsq : α * X^2 ≤ √α * X := by
      rw [show α * X^2 = (√α * X)^2 by rw [mul_pow, Real.sq_sqrt ha.le]]
      exact (sq (√α * X)).trans_le
        ((mul_le_mul_of_nonneg_left hy (by positivity)).trans (le_of_eq (mul_one _)))
    calc
      _ ≤ c / (2*C) * α^2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ √α * X := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hC.le)
        linarith
  · calc
      _ ≤ 1 * α^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ 1 := by nlinarith
      _ ≤ _ := hy

/-- Return to the normalization used in ShellEstimate. -/
theorem quadratic_normalize {c C c₅ d X : ℝ} (hC : 0 < C)
    (hc₅ : 0 < c₅) (hc₅' : c₅ ≤ 1) (hd : 1 ≤ d) (hX : 0 ≤ X)
    (h : c * (c₅/d)^2 ≤ C * (√(c₅/d) * X + (c₅/d) * X^2)) :
    min 1 (c / (2*C)) * c₅ * √c₅ ≤ d * √d * X := by
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hα : c₅ / d ≤ 1 := (div_le_one hd').mpr (hc₅'.trans hd)
  have h' := quadratic_absorb hC (div_pos hc₅ hd') hα hX h
  rw [Real.sqrt_div hc₅.le, ← mul_div_assoc _ c₅ d, div_mul_div_comm, div_le_iff₀ (by positivity),
    mul_comm X] at h'
  exact h'

theorem QuadraticEstimate.shell (hQ : QuadraticEstimate) : ShellEstimate := by
  obtain ⟨c, C, c₅, H, δ, hc, hC, hc₅, hc₅', hH, hδ, hQ⟩ := hQ
  refine ⟨min 1 (c / (2*C)) * c₅ * √c₅, H, δ, by positivity, hH, hδ, ?_⟩
  intro j
  apply (hQ j).mono
  intro n hn x η he he' r d hd
  refine quadratic_normalize hC hc₅ hc₅' (le_max_left _ _) ?_ (hn x η he he' hd)
  unfold shellError dilation h
  positivity

/-! ## Summing the contributions from the shells in (4) -/

namespace Dyadic

/-- Normalized contribution U_s/√s for an inner shell, with z = ε√K. -/
def inner (z s : ℝ) := (z*s + s^2) / √s

/-- Normalized bulk contribution U_W/√W. -/
def bulk (t η W : ℝ) := (min (√t) (η + t^2) + W^2) / √W

/-- The multiplier index j starts at zero. There are j inner shells and
one terminal bulk radius equal to 2^(j+1) H t. -/
def linear (r t η H : ℝ) (j : ℕ) :=
  bulk t η (dilation H j * t) +
    ∑ i ∈ Finset.range j, inner ((η+t^2)*√r) (dilation H i * t)

/-- Quadratic contribution, using (U_s/√s)² = U_s²/s. -/
def squares (r t η H : ℝ) (j : ℕ) :=
  (bulk t η (dilation H j * t))^2 +
    ∑ i ∈ Finset.range j, (inner ((η+t^2)*√r) (dilation H i * t))^2

theorem square_weight (u : ℝ) {s : ℝ} (hs : 0 < s) :
    (u / √s)^2 = u^2 / s := by rw [div_pow, Real.sq_sqrt hs.le]

theorem inner_eq (z : ℝ) {s : ℝ} (hs : 0 < s) :
    inner z s = (z+s)*√s := by
  unfold inner
  rw [div_eq_iff (Real.sqrt_pos.mpr hs).ne', mul_assoc, Real.mul_self_sqrt hs.le]
  ring

/-- A geometric ratio valid simultaneously for both terms in the inner cost. -/
theorem inner_growth {z s : ℝ} (hz : 0 ≤ z) (hs : 0 < s) :
    4 * inner z s ≤ 3 * inner z (2*s) := by
  have hroot : 4*√s ≤ 3*√(2*s) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (by positivity : 0 ≤ 2*s)]
    linarith
  rw [inner_eq _ hs, inner_eq _ (by positivity : 0 < 2*s), mul_left_comm,
    mul_left_comm (3 : ℝ)]
  exact mul_le_mul (by linarith) hroot (by positivity) (by positivity)

/-- Sum all inner contributions by a constant times the value at W,
independently of the number of shells. -/
theorem sum_inner {z H t : ℝ} (hz : 0 ≤ z) (hH : 0 < H) (ht : 0 < t) (j : ℕ) :
    (∑ i ∈ Finset.range j, inner z (dilation H i * t)) ≤
      3 * inner z (dilation H j * t) := by
  induction j with
  | zero =>
    rw [Finset.sum_range_zero]
    unfold inner dilation
    positivity
  | succ j ih =>
    have hstep : dilation H (j+1) * t = 2 * (dilation H j * t) := by
      unfold dilation
      rw [pow_succ (2 : ℝ) (j+1)]
      ring
    rw [Finset.sum_range_succ, hstep]
    have hg := inner_growth hz (by unfold dilation; positivity : 0 < dilation H j * t)
    linarith

theorem linear_bound {r t η H : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (he : 0 < η)
    (hH : 0 < H) (j : ℕ) :
    linear r t η H j ≤ 4 * shellError r t η (dilation H j * t) := by
  let W := dilation H j * t
  have hW : 0 < W := by unfold W dilation; positivity
  have hterm : W^2 / √W = W * √W := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hW).ne', mul_assoc, Real.mul_self_sqrt hW.le, sq]
  have hbulk : bulk t η W = min (√t) (η+t^2) / √W + W * √W := by
    unfold bulk
    rw [add_div, hterm]
  unfold linear
  apply (add_le_add_right (sum_inner (show 0 ≤ (η+t^2)*√r by positivity) hH ht j) _).trans
  change bulk t η W + 3 * inner ((η+t^2)*√r) W ≤ 4 * shellError r t η W
  rw [hbulk, inner_eq _ hW]
  unfold shellError
  rw [Real.sqrt_mul hr]
  have hm : 0 ≤ min (√t) (η+t^2) / √W := by positivity
  have hw : 0 ≤ W * √W := by positivity
  have hz : 0 ≤ (η+t^2) * √r * √W := by positivity
  linarith

theorem squares_bound {r t η H : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (he : 0 < η)
    (hH : 0 < H) (j : ℕ) :
    squares r t η H j ≤ 16 * (shellError r t η (dilation H j * t))^2 := by
  let b := bulk t η (dilation H j * t)
  let v := fun i => inner ((η+t^2)*√r) (dilation H i * t)
  have hb : 0 ≤ b := by unfold b bulk dilation; positivity
  have hv (i : ℕ) (_ : i ∈ Finset.range j) : 0 ≤ v i := by
    unfold v inner dilation
    positivity
  have hsum := Finset.sum_nonneg hv
  have hlin : b + ∑ i ∈ Finset.range j, v i ≤ 4 * shellError r t η (dilation H j * t) :=
    linear_bound hr ht he hH j
  calc
    _ ≤ b^2 + (∑ i ∈ Finset.range j, v i)^2 :=
      add_le_add_right (Finset.sum_sq_le_sq_sum_of_nonneg hv) _
    _ ≤ (b + ∑ i ∈ Finset.range j, v i)^2 := by nlinarith [mul_nonneg hb hsum]
    _ ≤ (4 * shellError r t η (dilation H j * t))^2 :=
      (sq_le_sq₀ (add_nonneg hb hsum) ((add_nonneg hb hsum).trans hlin)).mpr hlin
    _ = _ := by rw [mul_pow]; norm_num

end Dyadic

/-- Starting point before summation. The linear and nonlinear estimates
use the weights from (4) and the same fixed constants on all scales. -/
def DyadicEstimate : Prop :=
  ∃ c C c₅ H δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₅ ∧ c₅ ≤ 1 ∧ 0 < H ∧ 0 < δ ∧
    ∀ j : ℕ, ∀ᶠ n in atTop, ∀ (x : Ground n) (η : ℝ), 0 < η → η ≤ δ →
      let r : ℝ := R n x η
      let d := excess r (h n)
      let α := c₅ / d
      d * h n ≤ δ →
      c * α^2 ≤ C * (√α * Dyadic.linear r (h n) η H j +
        α * Dyadic.squares r (h n) η H j)

theorem DyadicEstimate.quadratic (hD : DyadicEstimate) : QuadraticEstimate := by
  obtain ⟨c, C, c₅, H, δ, hc, hC, hc₅, hc₅', hH, hδ, hD⟩ := hD
  refine ⟨c, 16*C, c₅, H, δ, hc, by positivity, hc₅, hc₅', hH, hδ, ?_⟩
  intro j
  apply ((hD j).and (eventually_gt_atTop 0)).mono
  intro n hn x η he he' r d α X hd
  have hr : 0 ≤ r := by unfold r; positivity
  have ht := h_pos hn.2
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha : 0 ≤ α := (div_pos hc₅ hd').le
  have hX : 0 ≤ X := by unfold X shellError dilation; positivity
  have hlin : Dyadic.linear r (h n) η H j ≤ 16*X :=
    (Dyadic.linear_bound hr ht he hH j).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) hX)
  have hsq : Dyadic.squares r (h n) η H j ≤ 16*X^2 :=
    Dyadic.squares_bound hr ht he hH j
  apply (hn.1 x η he he' hd).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg α))
    (mul_le_mul_of_nonneg_left hsq ha)) hC.le).trans
  exact le_of_eq (by ring)

theorem DyadicEstimate.shell (hD : DyadicEstimate) : ShellEstimate := hD.quadratic.shell

end Thomson
