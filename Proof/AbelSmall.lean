module

public import EmailRates

@[expose] public section

/-!
# Retaining a short-distance penalty after the compact correction

Only the lower estimate from Abel inversion is needed here. For all
sufficiently large populations the scaled arc of a chord of length at
most 6.3 h lies inside the planar estimate up to 6.4. The compact
subtraction can cost half the quadratic coefficient only inside its
support, where the distance from the first lattice shell exceeds one.
-/
noncomputable section
namespace Thomson.Email
open Real Filter Topology

theorem arc_cubic_scalar {d : ℝ} (hd : 0 < d) (le : d ≤ 2) :
    d ≤ 2*arcsin (d/2) ∧ 2*arcsin (d/2) ≤ d+d^3/3 := by
  let a := arcsin (d/2)
  have ha : 0 ≤ a := Real.arcsin_nonneg.mpr (by positivity)
  have eq : sin a = d/2 := Real.sin_arcsin (by linarith) (by linarith)
  have coeff : (1:ℝ)/2 ≤ 2/π :=
    (le_div_iff₀ pi_pos).mpr (by linarith only [pi_le_four])
  have up : a ≤ d := by
    have lower := (mul_le_mul_of_nonneg_right coeff ha).trans
      (Real.mul_le_sin ha (Real.arcsin_le_pi_div_two _))
    linarith only [lower,eq]
  change d ≤ 2*a ∧ 2*a ≤ d+d^3/3
  constructor
  · linarith only [Real.sin_le ha,eq]
  · linarith only [Real.sin_ge_sub_cube ha,eq,pow_le_pow_left₀ ha up 3]

theorem scaled_arc_bounds {s t : ℝ} (hs : 0 < s) (small : s ≤ 1/100)
    (ht : 0 < t) (near : t ≤ 6.3) :
    0 < 2*arcsin (s*t/2)/s ∧ 2*arcsin (s*t/2)/s ≤ 6.4 := by
  have d : s*t ≤ 6.3*s := by linarith only [mul_le_mul_of_nonneg_left near hs.le]
  obtain ⟨lo,hi⟩ := arc_cubic_scalar (mul_pos hs ht) (by linarith only [d,small])
  have sq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le small 2) hs.le
  refine ⟨div_pos ((mul_pos hs ht).trans_le lo) hs,(div_le_iff₀ hs).mpr ?_⟩
  linarith only [hi,d,pow_le_pow_left₀ (mul_pos hs ht).le d 3,sq,hs]

/-- A pointwise form with an explicit condition on the correction size. -/
theorem Deficit.after_correction {C : ℝ} (P : Deficit C) {u ε : ℝ}
    (hu : 0 < u) (near : u ≤ 6.4) (tiny : ε ≤ P.β/2) :
    P.β/2 * (u-LocalGap.spacing)^2 ≤
      P.Φ u - (if u ≤ √2 then ε else 0) := by
  have gap := P.quad u hu near
  split
  · next supp =>
    have sep : 1 ≤ LocalGap.spacing - u := by
      have root : √(2:ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      linarith only [root,supp,spacing_floor]
    have lower : 1 ≤ (u-LocalGap.spacing)^2 := by
      rw [← neg_sq (u-LocalGap.spacing),neg_sub]
      simpa using pow_le_pow_left₀ zero_le_one sep 2
    linarith only [gap,tiny,mul_le_mul_of_nonneg_left lower P.pos.le]
  · linarith only [gap,mul_nonneg P.pos.le (sq_nonneg (u-LocalGap.spacing))]

theorem small_from_abel {C : ℝ} (P : Deficit C) :
    ∀ᶠ n in Filter.atTop, ∀ W : ℝ → ℝ,
      (∀ t : ℝ, 0 < t → t ≤ 6.3 →
        W t ≥ P.Φ (2*Real.arcsin (h n*t/2)/h n) -
          (if 2*Real.arcsin (h n*t/2)/h n ≤ Real.sqrt 2 then
            (1/1000000)*(h n)^2 else 0)) →
      CircleSix.Gap n W (P.β/2) := by
  have decay : Tendsto (fun n => (1/1000000)*(h n)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (h_zero.pow 2).const_mul ((1:ℝ)/1000000)
  have pos := P.pos
  filter_upwards [eventually_gt_atTop 0,
    h_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    decay.eventually (ge_mem_nhds (by positivity : 0 < P.β/2))] with n hn hs tiny
  intro W lower t ht near
  have bound : t ≤ 6.3 := by linarith only [near]
  obtain ⟨hu,up⟩ := scaled_arc_bounds (h_pos hn) hs ht bound
  exact (P.after_correction hu up tiny).trans (lower t ht bound)

end Thomson.Email
