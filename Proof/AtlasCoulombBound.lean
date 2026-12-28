module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The mixed third derivative of the Coulomb kernel

The inputs a, b, c, d, e represent the x, xx, y, xy, xxy derivatives
of squared distance. The bounds separate the contribution of the
second derivative of the first cell chart, controlled by P.
-/
noncomputable section
namespace Thomson.Competitor

def mixedKernel (r a b c d e : ℝ) :=
  (-15/8)*a^2*c/r^7 + (3/4)*(2*a*d+b*c)/r^5 - (1/2)*e/r^3

theorem mixedKernel_bound {R L P r a b c d e : ℝ}
    (hR : 0 < R) (hL : 1 ≤ L) (hP : 0 ≤ P) (hr : R/2 ≤ r)
    (ha : |a| ≤ L*R) (hb : |b| ≤ L*(1+P*R)) (hc : |c| ≤ L*R)
    (hd : |d| ≤ L) (he : |e| ≤ L*P) :
    |mixedKernel r a b c d e| ≤ 1000*L^3*((R^4)⁻¹ + P*(R^3)⁻¹) := by
  have lp : 0 < L := zero_lt_one.trans_le hL
  have rp : 0 < r := (half_pos hR).trans_le hr
  have first : |(-15/8)*a^2*c/r^7| ≤ (15/8)*(L*R)^2*(L*R)/(R/2)^7 := by
    rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (pow_pos rp _),
      show |(-15/8:ℝ)| = 15/8 by norm_num]
    gcongr
  have cross : |2*a*d+b*c| ≤ 2*(L*R)*L + (L*(1+P*R))*(L*R) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  have second : |(3/4)*(2*a*d+b*c)/r^5| ≤
      (3/4)*(2*(L*R)*L + (L*(1+P*R))*(L*R))/(R/2)^5 := by
    rw [abs_div,abs_mul,abs_of_pos (pow_pos rp _),abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
    gcongr
  have third : |(1/2)*e/r^3| ≤ (1/2)*(L*P)/(R/2)^3 := by
    rw [abs_div,abs_mul,abs_of_pos (pow_pos rp _),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    gcongr
  have l2 : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
  have l1 : L ≤ L^3 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ (3:ℕ) by decide)
  unfold mixedKernel
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add first second))
    third).trans ?_)
  calc
    _ = 240*L^3*(R^4)⁻¹ + L^2*(72*(R^4)⁻¹ + 24*P*(R^3)⁻¹) + 4*L*P*(R^3)⁻¹ := by
      field_simp
      ring
    _ ≤ 240*L^3*(R^4)⁻¹ + L^3*(72*(R^4)⁻¹ + 24*P*(R^3)⁻¹) + 4*L^3*P*(R^3)⁻¹ := by
      gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ L^3*(R^4)⁻¹ by positivity,
        show 0 ≤ L^3*P*(R^3)⁻¹ by positivity]

end Thomson.Competitor
