module

public import RadialJet

@[expose] public section

/-!
# Two integrations by parts for the radial operator

The flux is the sum of two weighted Wronskians. We differentiate it
pointwise, so no regularity across a join in the fourth derivative is
required. The pointwise bounds apply on the tail beginning at radius one.
-/
noncomputable section
namespace Thomson.Email.Jet4
open Real

def flux (f : Jet4) (s : ℝ) (j jp : ℝ → ℝ) (r : ℝ) :=
  (1+s^2)*(r*(f.d r*j r - f.v r*jp r)) + r*(f.opD r*j r - f.op r*jp r)

variable {f : Jet4} {s r b : ℝ} {j jp : ℝ → ℝ}

theorem op_deriv (hr : 0 < r) (hf : f.Smooth r) : HasDerivAt f.op (f.opD r) r := by
  apply ((hf.d0.sub hf.d2).sub (hf.d1.div (hasDerivAt_id' r) hr.ne')).congr_deriv
  unfold opD
  field_simp
  ring

theorem opD_deriv (hr : 0 < r) (hf : f.Smooth r) :
    HasDerivAt f.opD (f.op r - f.opD r / r - f.op2 r) r := by
  have id' := hasDerivAt_id' r
  have dsq : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by
    apply (id'.pow 2).congr_deriv
    norm_num
  apply (((hf.d1.sub hf.d3).sub (hf.d2.div id' hr.ne')).add
    (hf.d1.div dsq (pow_ne_zero _ hr.ne'))).congr_deriv
  unfold op opD op2
  field_simp
  ring

private theorem wronskian_deriv {u du : ℝ → ℝ} {a : ℝ} (hr : 0 < r)
    (hu : HasDerivAt u (du r) r) (hd : HasDerivAt du (u r - du r / r - a) r)
    (hj : HasDerivAt j (jp r) r) (hp : HasDerivAt jp (-(s^2)*j r - jp r / r) r) :
    HasDerivAt (fun t => t*(du t*j t - u t*jp t)) (j r * (r*((1+s^2)*u r - a))) r := by
  apply ((hasDerivAt_id' r).mul ((hd.mul hj).sub (hu.mul hp))).congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

theorem flux_deriv (hr : 0 < r) (hf : f.Smooth r)
    (hj : HasDerivAt j (jp r) r) (hp : HasDerivAt jp (-(s^2)*j r - jp r / r) r) :
    HasDerivAt (f.flux s j jp) (j r * (r * ((1+s^2)^2*f.v r - f.op2 r))) r := by
  have hd : HasDerivAt f.d (f.v r - f.d r / r - f.op r) r := by
    apply hf.d1.congr_deriv
    unfold op
    ring
  have one := wronskian_deriv hr hf.d0 hd hj hp
  have two := wronskian_deriv hr (op_deriv hr hf) (opD_deriv hr hf) hj hp
  apply ((one.const_mul (1+s^2)).add two).congr_deriv
  ring

private theorem div_bound {z : ℝ} (hr : 1 ≤ r) (hz : |z| ≤ b) (k : ℕ) :
    |z / r^k| ≤ b := by
  rw [abs_div,abs_of_nonneg (zero_le_one.trans (one_le_pow₀ hr))]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hr)).trans hz

theorem op2_bound (hr : 1 ≤ r) (hf : f.Bound r b) : |f.op2 r| ≤ 10*b := by
  have d1 : |f.d r/r| ≤ b := by simpa using div_bound hr hf.b1 1
  have d3 : |f.g r/r| ≤ b := by simpa using div_bound hr hf.b3 1
  unfold op2
  rw [mul_div_assoc 2 (f.d r) r,mul_div_assoc 2 (f.g r) r]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hf.b0,abs_le.mp hf.b2,abs_le.mp d1,
    abs_le.mp hf.b4,abs_le.mp d3,abs_le.mp (div_bound hr hf.b2 2),
    abs_le.mp (div_bound hr hf.b1 3)]

theorem op_bound (hr : 1 ≤ r) (hf : f.Bound r b) : |f.op r| ≤ 3*b := by
  have d1 : |f.d r/r| ≤ b := by simpa using div_bound hr hf.b1 1
  unfold op
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hf.b0,abs_le.mp hf.b2,abs_le.mp d1]

theorem opD_bound (hr : 1 ≤ r) (hf : f.Bound r b) : |f.opD r| ≤ 4*b := by
  have d2 : |f.e r/r| ≤ b := by simpa using div_bound hr hf.b2 1
  unfold opD
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hf.b1,abs_le.mp hf.b3,abs_le.mp d2,
    abs_le.mp (div_bound hr hf.b1 2)]

theorem flux_bound (hr : 1 ≤ r) (hf : f.Bound r b) (hs : 0 < s)
    (hj : |j r| ≤ 1) (hp : |jp r| ≤ s) :
    |f.flux s j jp r| ≤ (10+s^2)*(1+s)*(r*b) := by
  have br : 0 ≤ b := (abs_nonneg _).trans hf.b0
  have rp : 0 ≤ r := zero_le_one.trans hr
  have wr {u v B : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
      |r*(u*j r - v*jp r)| ≤ r*(B*(1+s)) := by
    rw [abs_mul,abs_of_nonneg rp]
    apply mul_le_mul_of_nonneg_left _ rp
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,mul_add B, mul_one]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hj).trans hu)
      (mul_le_mul hv hp (abs_nonneg _) ((abs_nonneg _).trans hv))
  have one := wr hf.b1 hf.b0
  have two := wr (opD_bound hr hf) ((op_bound hr hf).trans (by linarith only [br] : 3*b ≤ 4*b))
  unfold flux
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (1+s^2),abs_of_nonneg (by positivity : 0 ≤ 1+s^2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left one (by positivity)) two).trans ?_
  linarith only [show 0 ≤ (1+s)*(r*b) by positivity]

end Thomson.Email.Jet4
