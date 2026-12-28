module

public import RadialBounds

@[expose] public section

/-! The squared-radius coordinate on complex disks about the positive ray. -/
noncomputable section
namespace Thomson.Email
open Filter Real

def profileRate : ℝ := Real.sqrt 3 / 2 / (4 * Real.pi)

def profileSquare (w : ℂ) := (profileRate : ℂ) * w^2

theorem profileRate_pos : 0 < profileRate := by
  unfold profileRate
  positivity

theorem profileSquare_real (r : ℝ) : profileSquare (r : ℂ) = (radialSquared r : ℂ) := by
  rw [profileSquare, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← rescale_radial, scaled_norm, profileRate]
  congr 1
  ring

theorem profileSquare_disk {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ r : ℝ in atTop, ∀ z ∈ Metric.closedBall (r : ℂ) 2,
      0 ≤ (profileSquare z).re ∧
      -(profileSquare z).re + C * |(profileSquare z).im| ≤ -(profileRate / 2 * r^2) := by
  filter_upwards [eventually_ge_atTop (32*(C+1))] with r hr
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have re := (Complex.abs_re_le_norm _).trans hz
  have im := (Complex.abs_im_le_norm _).trans hz
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at re
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at im
  have rp : 0 ≤ r := by linarith only [hc,hr]
  have xlo : (r-2)^2 ≤ z.re^2 :=
    pow_le_pow_left₀ (by linarith only [hc,hr]) (by linarith only [re.1]) _
  have yhi : z.im^2 ≤ 2^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) im _
  have realPart : r^2 - 4*r ≤ (z^2).re := by
    rw [pow_two z, Complex.mul_re]
    linarith only [xlo,yhi]
  have xhi : |z.re| ≤ 2*r := by
    rw [abs_le]
    constructor <;> linarith only [re.1,re.2,hc,hr]
  have imagPart : |(z^2).im| ≤ 8*r := by
    rw [pow_two z, Complex.mul_im, mul_comm z.im z.re, ← two_mul, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul]
    linarith only [mul_le_mul xhi im (abs_nonneg _) (by positivity)]
  have low : r^2/2 + C * |(z^2).im| ≤ (z^2).re := by
    linarith only [realPart, mul_le_mul_of_nonneg_left imagPart hc,
      mul_le_mul_of_nonneg_right hr rp, rp, mul_nonneg hc rp]
  have h := profileRate_pos
  simp only [profileSquare, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul, abs_of_pos h]
  constructor
  · exact mul_nonneg h.le (le_trans (by positivity) low)
  · linarith only [mul_le_mul_of_nonneg_left low h.le]

end Thomson.Email
