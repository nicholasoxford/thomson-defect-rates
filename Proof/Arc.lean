module

public import Hexagon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Chord and intrinsic tolerances on the unit sphere

The comparison holds for the entire chord interval [0,2], including
coincident and antipodal points. In both directions the induced change
in relative tolerance is bounded by eight times the squared spacing.
-/

noncomputable section
namespace Thomson

/-- Great-circle distance of two unit vectors, in radians. -/
def arc (p q : Point) : ℝ := 2 * Real.arcsin (dist p q / 2)

/-- Jordan's inequality bounds the half-angle by the chord. The cubic
lower bound on sine then controls the excess in arc length. -/
theorem arc_cubic {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    dist p q ≤ arc p q ∧ arc p q ≤ dist p q + (dist p q)^3 / 3 := by
  let a := Real.arcsin (dist p q / 2)
  have pos : 0 ≤ dist p q := dist_nonneg
  have diameter : dist p q ≤ 2 := by
    linarith only [dist_le_norm_add_norm p q, hp, hq]
  have ha : 0 ≤ a := Real.arcsin_nonneg.mpr (by positivity)
  have hs : Real.sin a = dist p q / 2 := Real.sin_arcsin (by linarith) (by linarith)
  have coeff : (1 : ℝ)/2 ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_le_four])
  have bound : a ≤ dist p q := by
    have lower := (mul_le_mul_of_nonneg_right coeff ha).trans
      (Real.mul_le_sin ha (Real.arcsin_le_pi_div_two _))
    linarith only [lower, hs]
  change dist p q ≤ 2*a ∧ 2*a ≤ dist p q + (dist p q)^3 / 3
  constructor
  · linarith only [Real.sin_le ha, hs]
  · linarith only [Real.sin_ge_sub_cube ha, hs, pow_le_pow_left₀ ha bound 3]

theorem arc_bounds {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    dist p q ≤ arc p q ∧ arc p q ≤ dist p q + (dist p q)^3 := by
  obtain ⟨lo, hi⟩ := arc_cubic hp hq
  exact ⟨lo, hi.trans (add_le_add le_rfl (div_le_self (by positivity) (by norm_num)))⟩

theorem arc_close {p q : Point} {η σ : ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hs : 0 ≤ σ) (he : η ≤ 1/10) (close : |dist p q - σ| ≤ η * σ) :
    |arc p q - σ| ≤ (η + 8 * σ^2) * σ := by
  obtain ⟨lo, hi⟩ := arc_bounds hp hq
  obtain ⟨left, right⟩ := abs_le.mp close
  have near : dist p q ≤ 2*σ := by linarith [mul_le_mul_of_nonneg_right he hs]
  have cube := pow_le_pow_left₀ dist_nonneg near 3
  rw [abs_le]
  constructor <;> linarith only [left, right, lo, hi, cube, pow_nonneg hs 3]

/-- Reverse transfer when the intrinsic distance is known to be close. -/
theorem chord_close {p q : Point} {η σ : ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hs : 0 ≤ σ) (he : η ≤ 1/10) (close : |arc p q - σ| ≤ η * σ) :
    |dist p q - σ| ≤ (η + 8 * σ^2) * σ := by
  obtain ⟨lo, hi⟩ := arc_bounds hp hq
  obtain ⟨left, right⟩ := abs_le.mp close
  have near : dist p q ≤ 2*σ := by linarith [mul_le_mul_of_nonneg_right he hs]
  have cube := pow_le_pow_left₀ dist_nonneg near 3
  rw [abs_le]
  constructor <;> linarith only [left, right, lo, hi, cube, pow_nonneg hs 3]

/-- An actual chord-test witness also works with the intrinsic closed ball,
provided the enlarged tolerance is still at most 1/10. No assumption
about ties or about sites just outside the chord ball is necessary. -/
theorem Hexagon.arcWitness {n : ℕ} {x : Config n} {η : ℝ} {i : Fin n}
    (good : Hexagon x η i) (unit : ∀ j, ‖x j‖ = 1)
    (small : η + 8 * spacing n ^ 2 ≤ 1/10) :
    ∃ y : Fin 6 → Fin n, Function.Injective y ∧ Cyclic (x i) (x ∘ y) ∧
      (∀ k, (k ≠ i ∧ arc (x i) (x k) ≤ (11 / 10) * spacing n) ↔ ∃ j, y j = k) ∧
      ∀ j, |arc (x i) (x (y j)) - spacing n| ≤ (η + 8 * spacing n ^ 2) * spacing n ∧
        |arc (x (y j)) (x (y (j+1))) - spacing n| ≤
          (η + 8 * spacing n ^ 2) * spacing n := by
  obtain ⟨y, inj, cyclic, ball, lengths⟩ := good
  have hs := spacing_nonneg n
  have he : η ≤ 1/10 := by linarith only [small, sq_nonneg (spacing n)]
  have radii (j : Fin 6) :=
    arc_close (unit i) (unit (y j)) hs he (lengths j).1
  refine ⟨y, inj, cyclic, ?_, fun j => ⟨radii j, ?_⟩⟩
  · intro k
    constructor
    · rintro ⟨ne, near⟩
      exact (ball k).mp ⟨ne, (arc_bounds (unit i) (unit k)).1.trans near⟩
    · rintro ⟨j, rfl⟩
      refine ⟨((ball _).mpr ⟨j, rfl⟩).1, ?_⟩
      linarith only [(abs_le.mp (radii j)).2, mul_le_mul_of_nonneg_right small hs]
  · exact arc_close (unit _) (unit _) hs he (lengths j).2

end Thomson
