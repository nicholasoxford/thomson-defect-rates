module

public import EmailRates

@[expose] public section

/-!
# From the three normalized interval estimates to the short-range gap
The positive common factor in AtomicBound absorbs integration over the
selected Gaussian parameters and the normalization of the transformed
minorant. The interval estimates themselves remain inputs.
-/
noncomputable section
namespace Thomson.Email

/-- The three estimates for the retained term on the proposed radius range. -/
def AtomicBound (Φ : ℝ → ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ r : ℝ, 0 < r → r ≤ 6.4 →
    let v := (r/LocalGap.spacing)^2
    (v ≤ 1 → k*0.032*(v-1)^2 ≤ Φ r) ∧
    (1 ≤ v → v ≤ 2 → k*0.007*(v-1)^2 ≤ Φ r) ∧
    (2 ≤ v → v ≤ 3 → k*0.00024*(v-3)^2 ≤ Φ r)

private theorem first_shell {a r : ℝ} (ha : 0 < a) (top : a ≤ 4) (hr : 0 < r) :
    (r-a)^2 ≤ 16*((r/a)^2-1)^2 := by
  have eq : (r-a)^2 * (r/a+1)^2 = a^2 * ((r/a)^2-1)^2 := by
    field_simp
    ring
  calc
    _ ≤ (r-a)^2 * (r/a+1)^2 := le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (by linarith only [div_pos hr ha] : 1 ≤ r/a+1))
    _ = _ := eq
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [pow_le_pow_left₀ ha.le top 2]) (sq_nonneg _)

/-- In particular, the normalized radius stays uniformly short of the
next zero at v = 3. -/
theorem atomic_gap {Φ : ℝ → ℝ} (bd : AtomicBound Φ) :
    ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ 6.4 →
      β*(r-LocalGap.spacing)^2 ≤ Φ r := by
  obtain ⟨k,hk,bound⟩ := bd
  let a := LocalGap.spacing
  have ap : 0 < a := LocalGap.spacing_pos
  have low : 38/10 ≤ a :=
    (mul_le_mul_iff_left₀ (h_pos (by decide : 0 < 1))).mp (CircleSix.scale_bounds (n := 1)).1
  have high : a ≤ 383/100 :=
    (mul_le_mul_iff_left₀ (h_pos (by decide : 0 < 1))).mp (CircleSix.scale_bounds (n := 1)).2
  refine ⟨k/3000000,by positivity,?_⟩
  intro r hr top
  let v := (r/a)^2
  obtain ⟨one,two,three⟩ := bound r hr top
  have first : (r-a)^2 ≤ 16*(v-1)^2 := first_shell ap (by linarith only [high]) hr
  have basic : k/3000000*(r-a)^2 ≤ k*0.007*(v-1)^2 := by
    linarith only [mul_le_mul_of_nonneg_left first hk.le,
      mul_nonneg hk.le (sq_nonneg (v-1))]
  rcases le_total v 1 with h | h
  · refine basic.trans ((mul_le_mul_of_nonneg_right ?_ (sq_nonneg (v-1))).trans (one h))
    linarith only [hk]
  rcases le_total v 2 with u | u
  · exact basic.trans (two h u)
  have cap : v ≤ 2.85 := by
    have ratio : r/a ≤ 32/19 := (div_le_iff₀ ap).mpr (by linarith only [top,low])
    exact (pow_le_pow_left₀ (div_pos hr ap).le ratio 2).trans (by norm_num)
  have sep : 0.15^2 ≤ (v-3)^2 := by
    rw [← neg_sq (v-3)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [cap]) 2
  have short : (r-a)^2 ≤ 16 := by
    have d : |r-a| ≤ 4 := abs_le.mpr ⟨by linarith only [hr,high],by linarith only [top,low]⟩
    linarith only [pow_le_pow_left₀ (abs_nonneg _) d 2, sq_abs (r-a)]
  refine le_trans ?_ (three u (by linarith only [cap]))
  change k/3000000*(r-a)^2 ≤ k*0.00024*(v-3)^2
  linarith only [mul_le_mul_of_nonneg_left short hk.le,
    mul_le_mul_of_nonneg_left sep hk.le,hk]

end Thomson.Email
