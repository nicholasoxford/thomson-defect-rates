module

public import CircleSix

@[expose] public section

/-!
# Local two-step test using only chords

The probe circle has radius 0.82 times the target separation. Its
covering balls have radius 0.81. We test pair lengths up to 1.64.
-/

noncomputable section
namespace Thomson.CircleSix
open Real
variable {σ a b d r s u : ℝ}

private theorem range_sq (pos : 0 < σ)
    (lo : 999/1000*σ ≤ a) (hi : a ≤ 1001/1000*σ) :
    997/1000*σ^2 ≤ a^2 ∧ a^2 ≤ 1003/1000*σ^2 := by
  have l := pow_le_pow_left₀ (by positivity) lo 2
  have h := pow_le_pow_left₀ ((by positivity : 0 ≤ 999/1000*σ).trans lo) hi 2
  constructor <;> linarith only [l,h,sq_nonneg σ]

private theorem fourth (pos : 0 < σ) (small : σ ≤ 1/100)
    (hi : a^2 ≤ 1003/1000*σ^2) (up : b^2 ≤ 1003/1000*σ^2) :
    a^2*b^2 ≤ 1/1000*σ^2 := by
  have z := pow_le_pow_left₀ pos.le small 2
  have y : a^2 ≤ 1/2000 := by linarith
  linarith only [mul_le_mul_of_nonneg_right y (sq_nonneg b),up,sq_nonneg σ]

theorem probe_cos (pos : 0 < σ) (small : σ ≤ 1/100)
    (lo : 999/1000*σ ≤ a) (hi : a ≤ 1001/1000*σ)
    (rad : b = 82/100*σ) (close : d ≤ 81/100*σ) (nn : 0 ≤ d)
    (prod : 0 ≤ r) (le : r ≤ a*b)
    (cosine : d^2 = a^2 + b^2 - 2*r*u - a^2*b^2/2) :
    3/5 < u := by
  have ha := range_sq pos lo hi
  subst b
  have hw := fourth pos small ha.2
    (show (82/100*σ)^2 ≤ 1003/1000*σ^2 by linarith [sq_nonneg σ])
  by_contra! h
  linarith only [pow_le_pow_left₀ nn close 2, ha.1, hw, le,
    mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 82/100*σ),
    cosine,mul_le_mul_of_nonneg_left h prod,sq_pos_of_pos pos]

theorem next_cos (pos : 0 < σ) (small : σ ≤ 1/100)
    (lo : 999/1000*σ ≤ a) (hi : a ≤ 1001/1000*σ)
    (lo' : 999/1000*σ ≤ b) (hi' : b ≤ 1001/1000*σ)
    (rim : d ≤ 164/100*σ → d ≤ 1001/1000*σ) (nn : 0 ≤ d)
    (prod : 0 ≤ r) (le : r ≤ a*b)
    (cosine : d^2 = a^2 + b^2 - 2*r*u - a^2*b^2/2)
    (broad : -(7/25) ≤ u) : 2/5 ≤ u := by
  have ha := range_sq pos lo hi
  have hb := range_sq pos lo' hi'
  have lp : r ≤ 1003/1000*σ^2 := by linarith only [le,ha.2,hb.2,sq_nonneg (a-b)]
  have hw := fourth pos small ha.2 hb.2
  have near : d ≤ 164/100*σ := by
    by_contra! far
    have low := pow_le_pow_left₀ (by positivity) far.le 2
    linarith only [low, ha.2,hb.2,lp,mul_le_mul_of_nonneg_left broad prod,cosine,
      mul_nonneg (sq_nonneg a) (sq_nonneg b), sq_pos_of_pos pos]
  by_contra! h
  linarith only [pow_le_pow_left₀ nn (rim near) 2,ha.1,hb.1,hw,lp,cosine,
    mul_le_mul_of_nonneg_left h.le prod,sq_pos_of_pos pos]

end Thomson.CircleSix
