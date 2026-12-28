module

public import CellKernel

@[expose] public section

/-!
# Uniform Taylor error for the deformed Gaussian

For a squared length u in the Gaussian exponent the linear and quadratic
factors in u are absorbed by a change of time from t to t/4. Averaging
over the three rotations leaves the unperturbed term at the original
time. The remaining trace contribution is quadratic for determinant one.
-/

noncomputable section
namespace Thomson.Competitor.Planar

open Real

private theorem exp_quadratic {z v : ℝ} (hv : 0 ≤ v) (hz : z ≤ v) :
    exp z ≤ 1 + z + z^2 * exp v := by
  have h : exp z - 1 ≤ z * exp z := by
    have b := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
    rw [← exp_add, neg_add_cancel, exp_zero] at b
    linarith only [b]
  have b : z * (exp z - 1) ≤ z^2 * exp v := by
    rcases le_total 0 z with hp | hn
    · calc
        _ ≤ z * (z * exp z) := mul_le_mul_of_nonneg_left h hp
        _ = z^2 * exp z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz) (sq_nonneg _)
    · have m := mul_le_mul_of_nonpos_left (add_one_le_exp z) hn
      have n := mul_le_mul_of_nonneg_left (one_le_exp hv) (sq_nonneg z)
      linarith only [m,n]
  linarith only [h,b]

theorem exp_taylor {u z : ℝ} (hu : 0 ≤ u) (hz : |z| ≤ u/2) :
    |exp (-u+z) - (1+z)*exp (-u)| ≤ z^2*exp (-u/2) := by
  have m := mul_le_mul_of_nonneg_right (add_one_le_exp z) (exp_pos (-u)).le
  have n := mul_le_mul_of_nonneg_right
    (exp_quadratic (by positivity : 0 ≤ u/2) ((le_abs_self z).trans hz)) (exp_pos (-u)).le
  rw [add_mul (1+z), mul_assoc (z^2), ← exp_add (u/2) (-u), show u/2 + -u = -u/2 by ring] at n
  rw [exp_add, mul_comm (exp (-u)), abs_of_nonneg (by linarith only [m])]
  linarith only [n]

theorem absorb_sq {u : ℝ} (hu : 0 ≤ u) :
    u^2*exp (-u/2) ≤ 64*exp (-u/4) := by
  have h : u/8 ≤ exp (u/8) := by linarith only [add_one_le_exp (u/8)]
  have sq := mul_self_le_mul_self (by positivity : 0 ≤ u/8) h
  rw [← exp_add, show u/8 + u/8 = u/4 by ring] at sq
  have b : u^2 ≤ 64 * exp (u/4) := by linarith only [sq]
  have m := mul_le_mul_of_nonneg_right b (exp_pos (-u/2)).le
  rw [mul_assoc, ← exp_add, show u/4 + -u/2 = -u/4 by ring] at m
  exact m

private theorem exp_perturb {u z σ : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ σ)
    (hz : |z| ≤ u/2) (hsq : z^2 ≤ σ*u^2) :
    exp (-u+z) ≤ (1+z) * exp (-u) + 64*σ*exp (-u/4) := by
  have h := (abs_le.mp (exp_taylor hu hz)).2
  have b := mul_le_mul_of_nonneg_right hsq (exp_pos (-u/2)).le
  have c := mul_le_mul_of_nonneg_left (absorb_sq hu) hs
  linarith only [h,b,c]

theorem gauss_taylor {g : Strain} (hg : g.norm2 ≤ 1/16) {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    gauss g t x ≤ (1 - π*t*(quad g x - quad Strain.zero x))*gauss Strain.zero t x +
      64*g.norm2*gauss Strain.zero (t/4) x := by
  let q := quad Strain.zero x
  have hq : 0 ≤ q := quad_zero_nonneg x
  have hp : 0 ≤ π*t := mul_nonneg pi_pos.le ht
  have h : |-(π*t*(quad g x - q))| ≤ π*t*q/2 := by
    have h1 : √g.norm2 ≤ 1/2 := (sqrt_le_left (by norm_num)).mpr (by linarith)
    have h2 : |quad g x - q| ≤ (1/2)*q :=
      (quad_diff_le g x).trans (mul_le_mul_of_nonneg_right h1 hq)
    rw [abs_neg, abs_mul, abs_of_nonneg hp]
    linarith only [mul_le_mul_of_nonneg_left h2 hp]
  have sq : (-(π*t*(quad g x - q)))^2 ≤ g.norm2 * (π*t*q)^2 := by
    rw [neg_sq, mul_pow, mul_pow (π*t) q, mul_left_comm g.norm2]
    exact mul_le_mul_of_nonneg_left (quad_diff_sq g x) (sq_nonneg _)
  have p := exp_perturb (mul_nonneg hp hq) g.norm2_nonneg h sq
  rw [show -(π*t*q) + -(π*t*(quad g x - q)) = -π*t*quad g x by ring,
    show -(π*t*q) = -π*t*q by ring,
    show -π*t*q/4 = -π*(t/4)*q by ring, ← sub_eq_add_neg] at p
  exact p

theorem quad_turn_sum (g : Strain) (x : Vec) :
    (quad g x - quad Strain.zero x) + (quad g.turn x - quad Strain.zero x) +
      (quad g.turn.turn x - quad Strain.zero x) = 3/2 * g.tr * quad Strain.zero x := by
  let w : Strain := ⟨x.1^2, 2*x.1*x.2, x.2^2⟩
  have val (f : Strain) : quad f x - quad Strain.zero x = w.lin f := by
    rw [quad_zero]
    simp only [quad, Strain.lin, w]
    ring
  rw [val, val, val, Strain.average_lin, quad_zero]
  change 3/2*(x.1^2 + x.2^2)*g.tr = _
  ring

private theorem trace_error {g : Strain} (hd : g.det = 1) {u : ℝ} (hu : 0 ≤ u) :
    -(3/2)*g.tr*u * exp (-u) ≤ g.norm2 * exp (-u/4) := by
  have b := (neg_le_abs g.tr).trans (Strain.trace_control hd)
  have c : -(3/2)*g.tr*u ≤ g.norm2 * exp (3*u/4) := by
    have v : 3*u/4 ≤ exp (3*u/4) := by linarith only [add_one_le_exp (3*u/4)]
    linarith only [mul_le_mul_of_nonneg_right b hu, mul_le_mul_of_nonneg_left v g.norm2_nonneg]
  have m := mul_le_mul_of_nonneg_right c (exp_pos (-u)).le
  rw [mul_assoc g.norm2, ← exp_add, show 3*u/4 + -u = -u/4 by ring] at m
  exact m

theorem gauss_turn_average {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    gauss g t x + gauss g.turn t x + gauss g.turn.turn t x ≤
      3*gauss Strain.zero t x + 193*g.norm2*gauss Strain.zero (t/4) x := by
  have h₁ := gauss_taylor hg ht x
  have h₂ := gauss_taylor (g := g.turn) (by rwa [Strain.turn_norm2]) ht x
  have h₃ := gauss_taylor (g := g.turn.turn) (by rwa [Strain.turn_norm2, Strain.turn_norm2]) ht x
  rw [Strain.turn_norm2] at h₂
  rw [Strain.turn_norm2, Strain.turn_norm2] at h₃
  have h₄ := congrArg (fun r => π*t*r*gauss Strain.zero t x) (quad_turn_sum g x)
  have h₅ := trace_error hd (mul_nonneg (mul_nonneg pi_pos.le ht) (quad_zero_nonneg x))
  rw [show exp (-(π*t*quad Strain.zero x)) = gauss Strain.zero t x by unfold gauss; ring_nf,
    show exp (-(π*t*quad Strain.zero x)/4) = gauss Strain.zero (t/4) x by unfold gauss; ring_nf] at h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Thomson.Competitor.Planar
