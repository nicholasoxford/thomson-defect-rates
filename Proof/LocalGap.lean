module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A quantitative gap for the extra-neighbor argument

Distances are in units of σ = a h. The forbidden distance 3h then equals
3 / a. The angle between two candidate rays can exceed π/6 by π/48.
We use only the rough bound π ≤ 4.
-/

namespace Thomson.LocalGap

open Real

noncomputable def spacing : ℝ := √(8 * π / √3)
noncomputable def cutoff : ℝ := 3 / spacing

theorem spacing_pos : 0 < spacing := by
  unfold spacing
  positivity

theorem cutoff_pos : 0 < cutoff := div_pos (by norm_num) spacing_pos

theorem cutoff_sq : (153 : ℝ) / 320 ≤ cutoff ^ 2 := by
  have rt : (17 : ℝ) / 10 ≤ √3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have rtpos : (0 : ℝ) < √3 := by positivity
  have den : 0 < 8 * π / √3 := by positivity
  unfold cutoff spacing
  rw [div_pow, Real.sq_sqrt den.le, le_div_iff₀ den, ← mul_div_assoc, div_le_iff₀ rtpos]
  linarith [Real.pi_le_four]

theorem cutoff_lower : (69 : ℝ) / 100 ≤ cutoff := by
  nlinarith [cutoff_sq, cutoff_pos]

/-- A concrete angular allowance. The proof uses the double-angle
formulas and cos(π/4) = √2 / 2. -/
theorem cos_bound {θ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ 3 * π / 16) :
    (82 : ℝ) / 100 ≤ Real.cos θ := by
  have rt : (√2 : ℝ) ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have s : 0 ≤ Real.sin (π / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have c := Real.cos_two_mul_eq_one_sub (π / 8)
  rw [show 2 * (π / 8) = π / 4 by linarith, Real.cos_pi_div_four] at c
  have b : (35 : ℝ) / 100 ≤ Real.sin (π / 8) := by nlinarith
  have m := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * θ) (y := π / 2 - π / 8)
    (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_pi_div_two_sub, Real.cos_two_mul] at m
  have p := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := θ)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  nlinarith

/-- A uniform bound on the quadratic, allowing a 1% radial error on
the star edge. The proof controls r² by its secant on [0.69, 1.10]. -/
theorem quadratic {r t c : ℝ} (hr : cutoff ≤ r) (hr' : r ≤ 11 / 10)
    (ht : 99 / 100 ≤ t) (ht' : t ≤ 101 / 100) (hc : 82 / 100 ≤ c) :
    r ^ 2 + t ^ 2 - 2 * r * t * c ≤ 9 / 20 := by
  have rlo := cutoff_lower.trans hr
  have rp : 0 ≤ r := by linarith
  have tp : 0 ≤ t := by linarith
  have rsec := mul_nonneg (sub_nonneg.mpr rlo) (sub_nonneg.mpr hr')
  have tsq := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 101 / 100 + t by linarith)
  have prod₁ := mul_le_mul_of_nonneg_left hc (mul_nonneg rp tp)
  have prod₂ := mul_le_mul_of_nonneg_left ht rp
  nlinarith only [rsec, tsq, prod₁, prod₂, hr']

/-- d is the extra site's distance to a nearby star vertex. An additive
slack of 1/50 in squared distance can absorb a projection error. -/
theorem strict_gap {r t θ d : ℝ}
    (hr : cutoff ≤ r) (hr' : r ≤ 11 / 10)
    (ht : 99 / 100 ≤ t) (ht' : t ≤ 101 / 100)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 3 * π / 16)
    (comparison : d ^ 2 ≤ r ^ 2 + t ^ 2 - 2 * r * t * Real.cos θ + 1 / 50) :
    d < cutoff := by
  have q := quadratic hr hr' ht ht' (cos_bound hθ hθ')
  by_contra! h
  nlinarith only [comparison, q, cutoff_sq, cutoff_pos, h]

/-- Six successive azimuths, with the first repeated after one turn.
A 58.5° lower gap bound implies a 67.5° upper bound. -/
def SixRays (α : ℕ → ℝ) : Prop :=
  α 6 = α 0 + 2 * π ∧ ∀ i < 6, 13 * π / 40 ≤ α (i + 1) - α i

theorem SixRays.cover {α : ℕ → ℝ} (rays : SixRays α) {φ : ℝ}
    (lo : α 0 ≤ φ) (hi : φ ≤ α 0 + 2 * π) :
    ∃ j : Fin 6, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 3 * π / 16 ∧
      Real.cos (φ - α j.val) = Real.cos θ := by
  obtain ⟨closed, gaps⟩ := rays
  have upper : ∀ i < 6, α (i + 1) - α i ≤ 3 * π / 8 := by
    intro i bound
    have g₀ := gaps 0 (by decide)
    have g₁ := gaps 1 (by decide)
    have g₂ := gaps 2 (by decide)
    have g₃ := gaps 3 (by decide)
    have g₄ := gaps 4 (by decide)
    have g₅ := gaps 5 (by decide)
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at * <;> linarith
  have last : φ ≤ α (5 + 1) := by rw [show 5+1 = (6:ℕ) by decide, closed]; exact hi
  have ex : ∃ n : ℕ, φ ≤ α (n + 1) := ⟨5, last⟩
  let i := Nat.find ex
  have ib : i < 6 := Nat.lt_succ_of_le (Nat.find_min' ex last)
  have right : φ ≤ α (i+1) := Nat.find_spec ex
  have left : α i ≤ φ := by
    by_cases h : i = 0
    · rw [h]; exact lo
    · have prior : i - 1 < Nat.find ex := show i - 1 < i by omega
      have p := Nat.find_min ex prior
      rw [show i - 1 + 1 = i by omega] at p
      exact le_of_not_ge p
  have span := upper i ib
  by_cases h : φ - α i ≤ 3 * π / 16
  · exact ⟨⟨i, ib⟩, φ - α i, sub_nonneg.mpr left, h, rfl⟩
  have almost : |φ - α (i+1)| ≤ 3 * π / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  have repr : ∃ j : Fin 6, Real.cos (φ - α j.val) = Real.cos (φ - α (i+1)) := by
    by_cases h' : i + 1 < 6
    · exact ⟨⟨i+1, h'⟩, rfl⟩
    · refine ⟨0, ?_⟩
      change Real.cos (φ - α 0) = _
      rw [show i+1 = 6 by omega, closed, ← sub_sub, Real.cos_sub_two_pi]
  obtain ⟨j, hj⟩ := repr
  exact ⟨j, _, abs_nonneg _, almost, hj.trans (Real.cos_abs _).symm⟩

section Chords

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection onto the tangent plane of the unit sphere at p. -/
noncomputable def proj (p q : E) : E := q - inner ℝ p q • p

private theorem center_dot {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    inner ℝ p q = 1 - dist p q ^ 2 / 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, hp, hq]
  ring

private theorem proj_sq {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖proj p q‖ ^ 2 = dist p q ^ 2 * (1 - dist p q ^ 2 / 4) := by
  rw [proj, norm_sub_sq_real, hq, real_inner_smul_right, real_inner_comm p q,
    norm_smul, hp, Real.norm_eq_abs, mul_one, sq_abs, center_dot hp hq]
  ring

theorem proj_lower {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (small : dist p q ≤ 11 / 100) : 997 / 1000 * dist p q ≤ ‖proj p q‖ := by
  have factor : (997 / 1000 : ℝ) ^ 2 ≤ 1 - dist p q ^ 2 / 4 := by
    nlinarith [dist_nonneg (x := p) (y := q)]
  have sq := mul_le_mul_of_nonneg_left factor (sq_nonneg (dist p q))
  rw [← proj_sq hp hq] at sq
  nlinarith only [sq, norm_nonneg (proj p q), dist_nonneg (x := p) (y := q)]

theorem chord_identity {p q z : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1) :
    dist q z ^ 2 = dist p q ^ 2 + dist p z ^ 2 -
      2 * inner ℝ (proj p q) (proj p z) - dist p q ^ 2 * dist p z ^ 2 / 2 := by
  unfold proj
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hp, real_inner_comm p q,
    center_dot hp hq, center_dot hp hz, center_dot hq hz]
  ring

/-- Verify the squared-distance comparison using unit norms and the cosine
of the angle between the tangent projections. -/
theorem comparison {p q z : E} {σ θ : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (hs : 0 < σ) (small : σ ≤ 1 / 10)
    (hr : dist p q / σ ≤ 11 / 10) (ht : dist p z / σ ≤ 11 / 10)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 3 * π / 16)
    (angle : inner ℝ (proj p q) (proj p z) =
      ‖proj p q‖ * ‖proj p z‖ * Real.cos θ) :
    (dist q z / σ)^2 ≤ (dist p q / σ)^2 + (dist p z / σ)^2 -
      2 * (dist p q / σ) * (dist p z / σ) * Real.cos θ + 1 / 50 := by
  have r := (div_le_iff₀ hs).mp hr
  have t := (div_le_iff₀ hs).mp ht
  have rp : 0 ≤ dist p q := dist_nonneg
  have tp : 0 ≤ dist p z := dist_nonneg
  have c₀ : 0 ≤ Real.cos θ := by linarith [cos_bound hθ hθ']
  have pr := proj_lower hp hq (by linarith)
  have pt := proj_lower hp hz (by linarith)
  have low := mul_le_mul_of_nonneg_right
    (mul_le_mul pr pt (by positivity) (norm_nonneg _)) c₀
  have upper := mul_le_mul r t tp (by positivity)
  have err := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (mul_nonneg rp tp)
  have id := chord_identity hp hq hz
  rw [angle] at id
  have vert := mul_nonneg (sq_nonneg (dist p q)) (sq_nonneg (dist p z))
  have slack : dist q z ^ 2 ≤ dist p q ^ 2 + dist p z ^ 2 -
      2 * dist p q * dist p z * Real.cos θ + σ ^ 2 / 50 := by
    nlinarith only [id, low, upper, err, vert, sq_nonneg σ]
  field_simp
  linarith only [slack]

/-- A covering direction and the comparison needed for an extra point z.
The data 'angles' identify the azimuths by their projected inner products. -/
theorem angularComparison {p z : E} {y : Fin 6 → E} {σ φ : ℝ} {α : ℕ → ℝ}
    (hp : ‖p‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (hz : ‖z‖ = 1)
    (hs : 0 < σ) (small : σ ≤ 1 / 10)
    (hr : dist p z / σ ≤ 11 / 10) (ht : ∀ j, dist p (y j) / σ ≤ 11 / 10)
    (rays : SixRays α) (lo : α 0 ≤ φ) (hi : φ ≤ α 0 + 2 * π)
    (angles : ∀ j, inner ℝ (proj p (y j)) (proj p z) =
      ‖proj p (y j)‖ * ‖proj p z‖ * Real.cos (φ - α j.val)) :
    ∃ j : Fin 6, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 3 * Real.pi / 16 ∧
      (dist (y j) z / σ)^2 ≤ (dist p z / σ)^2 + (dist p (y j) / σ)^2 -
        2 * (dist p z / σ) * (dist p (y j) / σ) * Real.cos θ + 1/50 := by
  obtain ⟨j, θ, h₀, hθ, eq⟩ := rays.cover lo hi
  have ang := angles j
  rw [eq] at ang
  have bound := comparison hp (hy j) hz hs small (ht j) hr h₀ hθ ang
  exact ⟨j, θ, h₀, hθ, by linarith only [bound]⟩

end Chords
end Thomson.LocalGap
