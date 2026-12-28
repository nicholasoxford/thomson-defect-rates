module

public import AtlasLeafSlope

@[expose] public section

/-! # Comparing all second partials of two generating functions

The residuals are evaluated at one physical height. Positivity of the
mixed partial removes the sign ambiguity in recovering it from its square.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real
namespace Jet
variable {j : Jet} {r u y : ℝ}

theorem Range.mixed_residuals (h : j.Range) (hu : |u| ≤ r) (hy : |y| ≤ r)
    (hr : 0 < r) (hs : r ≤ 1/10000) :
    1/20 ≤ j.P y ∧
    |resE (j.P y) (j.A u y) (j.B u y)| ≤ 10^6*r^2 ∧
    |resF (j.P y) (j.B u y) (j.C u y)| ≤ 10^6*r^2 := by
  have scaled := h.residuals (x := u/r) (y := y/r)
    (by rw [abs_div,abs_of_pos hr]; exact (div_le_one hr).mpr hu)
    (by rw [abs_div,abs_of_pos hr]; exact (div_le_one hr).mpr hy)
    (by rw [abs_of_pos hr]; exact hs : |r| ≤ 1/10000)
  rw [mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne'] at scaled
  refine ⟨?_,scaled⟩
  have d := mul_le_mul h.bounds.1 (hy.trans hs) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at d
  have t := pow_le_pow_left₀ (abs_nonneg _) (hy.trans hs) 2
  rw [sq_abs] at t
  unfold P
  linarith only [j.hp,h.p,(abs_le.mp d).2,t]

end Jet

theorem compare_partials {p a b c a' b' c' D E : ℝ} (hp : 1/20 ≤ p)
    (ha : 1/2 ≤ a) (ha' : 1/2 ≤ a')
    (hb : |b| ≤ 1) (hb' : |b'| ≤ 1)
    (he : |resE p a b| ≤ E) (he' : |resE p a' b'| ≤ E)
    (hf : |resF p b c| ≤ E) (hf' : |resF p b' c'| ≤ E)
    (db : |b-b'| ≤ D) :
    |a-a'| ≤ 40*(E+D) ∧ |c-c'| ≤ 40*(E+D) := by
  have pos : 0 < p := by linarith only [hp]
  have sq : |b^2-b'^2| ≤ 2*D := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans ((add_le_add hb hb').trans (by norm_num)))
      db (abs_nonneg _) (by norm_num)
  constructor
  · have eq : p*(a+a')*(a-a') = resE p a b - resE p a' b' + (b^2-b'^2) := by
      unfold resE
      ring
    have bound : |p*(a+a')*(a-a')| ≤ E+E+2*D := by
      rw [eq]
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add he he')) sq)
    have g : 1/20 ≤ p*(a+a') :=
      hp.trans (le_mul_of_one_le_right pos.le (by linarith only [ha,ha']))
    rw [abs_mul,abs_of_pos (by linarith only [g] : 0 < p*(a+a'))] at bound
    linarith only [bound,mul_le_mul_of_nonneg_right g (abs_nonneg (a-a'))]
  · have eq : p*(c-c') = resF p b c - resF p b' c' + (b-b') := by
      unfold resF
      ring
    have bound : |p*(c-c')| ≤ E+E+D := by
      rw [eq]
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add hf hf')) db)
    rw [abs_mul,abs_of_pos pos] at bound
    linarith only [bound,mul_le_mul_of_nonneg_right hp (abs_nonneg (c-c')),
      (abs_nonneg _).trans db]

end Thomson.Competitor.Cylinder

