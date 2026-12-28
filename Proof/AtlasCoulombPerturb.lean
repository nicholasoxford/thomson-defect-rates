module

public import AtlasCoulombBound

@[expose] public section

/-!
# Stability of the mixed Coulomb derivative on a shared chart

The reference chart is linear, so its xxy derivative of squared
distance vanishes. Separate changes of the polynomial numerators
from those of the inverse powers of distance. Each error loses only
three powers of the separation.
-/
noncomputable section
namespace Thomson.Competitor

private theorem product_change {x y u v A B X Y : ℝ} (hy : |y| ≤ B) (hu : |u| ≤ A)
    (dx : |x-u| ≤ X) (dy : |y-v| ≤ Y) : |x*y-u*v| ≤ X*B + A*Y := by
  rw [show x*y-u*v = (x-u)*y + u*(y-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul dx hy (abs_nonneg _) ((abs_nonneg _).trans dx))
    (mul_le_mul hu dy (abs_nonneg _) ((abs_nonneg _).trans hu))

private theorem power_change {x y K E : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K)
    (dt : |x-y| ≤ E) (m : ℕ) :
    |x^(m+1)-y^(m+1)| ≤ ((m:ℝ)+1)*K^m*E := by
  have hk := (abs_nonneg x).trans hx
  induction m with
  | zero => simpa using dt
  | succ m ih =>
    have byp : |y^(m+1)| ≤ K^(m+1) := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg y) hy _
    rw [pow_succ x (m+1),pow_succ y (m+1)]
    refine (product_change hx byp ih dt).trans_eq ?_
    rw [Nat.cast_succ,pow_succ K m]
    ring

private theorem inverse_change {R L P r r' : ℝ} (hR : 0 < R)
    (hr : R/2 ≤ r) (hr' : R/2 ≤ r') (dr : |r-r'| ≤ L*P*R^2) (m : ℕ) :
    |(r^(m+1))⁻¹-(r'^(m+1))⁻¹| ≤ ((m:ℝ)+1)*(2/R)^m*(4*L*P) := by
  have pos := (half_pos hR).trans_le hr
  have pos' := (half_pos hR).trans_le hr'
  have small {u : ℝ} (h : R/2 ≤ u) : |u⁻¹| ≤ 2/R := by
    rw [abs_of_pos (inv_pos.mpr ((half_pos hR).trans_le h)),
      show 2/R = (R/2)⁻¹ by ring]
    exact inv_anti₀ (half_pos hR) h
  have bound : |r⁻¹-r'⁻¹| ≤ 4*L*P := by
    rw [show r⁻¹-r'⁻¹ = (r'-r)/(r*r') by field_simp,abs_div,abs_sub_comm,
      abs_of_pos (mul_pos pos pos')]
    refine (div_le_div₀ ((abs_nonneg _).trans dr) dr
      (mul_pos (half_pos hR) (half_pos hR)) (mul_le_mul hr hr' (half_pos hR).le pos.le)).trans_eq ?_
    field_simp
    ring
  rw [← inv_pow,← inv_pow]
  exact power_change (small hr) (small hr') bound m

private theorem fraction_change {R L P r r' u v A X : ℝ} (hR : 0 < R)
    (hr : R/2 ≤ r) (hr' : R/2 ≤ r') (dr : |r-r'| ≤ L*P*R^2)
    (hv : |v| ≤ A) (du : |u-v| ≤ X) (m : ℕ) :
    |u/r^(m+1)-v/r'^(m+1)| ≤
      X*(2/R)^(m+1) + A*(((m:ℝ)+1)*(2/R)^m*(4*L*P)) := by
  have lo : |(r^(m+1))⁻¹| ≤ (2/R)^(m+1) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos ((half_pos hR).trans_le hr) _)),
      show 2/R = (R/2)⁻¹ by ring,inv_pow]
    exact inv_anti₀ (pow_pos (half_pos hR) _) (pow_le_pow_left₀ (half_pos hR).le hr _)
  rw [div_eq_mul_inv,div_eq_mul_inv v]
  exact product_change lo hv du (inverse_change hR hr hr' dr m)

private theorem cubic_change {R L P r r' a a' c c' : ℝ} (hR : 0 < R)
    (hL : 1 ≤ L) (hP : 0 ≤ P) (hr : R/2 ≤ r) (hr' : R/2 ≤ r')
    (ha : |a| ≤ L*R) (ha' : |a'| ≤ L*R)
    (hc : |c| ≤ L*R) (hc' : |c'| ≤ L*R)
    (dr : |r-r'| ≤ L*P*R^2) (da : |a-a'| ≤ L*P*R^2) (dc : |c-c'| ≤ L*P*R^2) :
    |a^2*c/r^7 - a'^2*c'/r'^7| ≤ 2176*L^4*P*(R^3)⁻¹ := by
  have lp : 0 < L := zero_lt_one.trans_le hL
  have b : |a'^2| ≤ (L*R)^2 := by rw [abs_pow]; gcongr
  have hv : |a'^2*c'| ≤ (L*R)^3 := by
    rw [abs_mul,pow_succ (L*R) 2]
    exact mul_le_mul b hc' (abs_nonneg _) (sq_nonneg _)
  have du : |a^2*c-a'^2*c'| ≤ 3*(L*R)^2*(L*P*R^2) := by
    refine (product_change hc b (power_change ha ha' da 1) dc).trans_eq ?_
    push_cast
    ring
  refine (fraction_change hR hr hr' dr hv du 6).trans ?_
  calc
    _ = (384*L^3 + 1792*L^4)*P*(R^3)⁻¹ := by
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      have hl : L^3 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hP
      linarith only [hl]

private theorem quadratic_change {R L P r r' a a' b b' c c' d d' : ℝ} (hR : 0 < R)
    (hL : 1 ≤ L) (hP : 0 ≤ P) (hr : R/2 ≤ r) (hr' : R/2 ≤ r')
    (ha' : |a'| ≤ L*R) (hb : |b| ≤ L) (hb' : |b'| ≤ L)
    (hc' : |c'| ≤ L*R) (hd : |d| ≤ L) (hd' : |d'| ≤ L)
    (dr : |r-r'| ≤ L*P*R^2) (da : |a-a'| ≤ L*P*R^2)
    (db : |b-b'| ≤ L*P*R) (dc : |c-c'| ≤ L*P*R^2) (dd : |d-d'| ≤ L*P*R) :
    |(2*a*d+b*c)/r^5 - (2*a'*d'+b'*c')/r'^5| ≤ 1152*L^4*P*(R^3)⁻¹ := by
  have lp : 0 < L := zero_lt_one.trans_le hL
  have hv : |2*a'*d'+b'*c'| ≤ 3*L^2*R := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2*(L*R)*L + L*(L*R) := by gcongr
      _ = _ := by ring
  have du : |2*a*d+b*c-(2*a'*d'+b'*c')| ≤ 6*L^2*P*R^2 := by
    rw [show 2*a*d+b*c-(2*a'*d'+b'*c') = 2*(a*d-a'*d')+(c*b-c'*b') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have x := product_change hd ha' da dd
    have y := product_change hb hc' dc db
    linarith only [x,y]
  refine (fraction_change hR hr hr' dr hv du 4).trans ?_
  calc
    _ = (192*L^2+960*L^3)*P*(R^3)⁻¹ := by
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      have h2 : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
      have h3 : L^3 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hP
      linarith only [h2,h3]

/-- Comparison with the linear reference chart at intermediate distance. -/
theorem mixedKernel_perturb {R L P r r' a a' b b' c c' d d' e : ℝ}
    (hR : 0 < R) (hL : 1 ≤ L) (hP : 0 ≤ P) (hr : R/2 ≤ r) (hr' : R/2 ≤ r')
    (ha : |a| ≤ L*R) (hb : |b| ≤ L) (hc : |c| ≤ L*R) (hd : |d| ≤ L)
    (ha' : |a'| ≤ L*R) (hb' : |b'| ≤ L) (hc' : |c'| ≤ L*R) (hd' : |d'| ≤ L)
    (dr : |r-r'| ≤ L*P*R^2) (da : |a-a'| ≤ L*P*R^2)
    (db : |b-b'| ≤ L*P*R) (dc : |c-c'| ≤ L*P*R^2)
    (dd : |d-d'| ≤ L*P*R) (he : |e| ≤ L*P) :
    |mixedKernel r a b c d e - mixedKernel r' a' b' c' d' 0| ≤
      100000 * L^4 * P * (R^3)⁻¹ := by
  have lp : 0 < L := zero_lt_one.trans_le hL
  have rp := (half_pos hR).trans_le hr
  have first := cubic_change hR hL hP hr hr' ha ha' hc hc' dr da dc
  have second := quadratic_change hR hL hP hr hr' ha' hb hb' hc' hd hd' dr da db dc dd
  have third : |e/r^3| ≤ 8 * L^4 * P * (R^3)⁻¹ := by
    rw [abs_div,abs_of_pos (pow_pos rp _)]
    have hl : L ≤ L^4 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ (4:ℕ) by decide)
    calc
      _ ≤ L^4*P/(R/2)^3 := by
        exact div_le_div₀ (by positivity) (he.trans (mul_le_mul_of_nonneg_right hl hP))
          (by positivity) (pow_le_pow_left₀ (half_pos hR).le hr _)
      _ = _ := by field_simp; ring
  have eq : mixedKernel r a b c d e - mixedKernel r' a' b' c' d' 0 =
      (-15/8) * (a^2*c/r^7 - a'^2*c'/r'^7) +
      (3/4) * ((2*a*d+b*c)/r^5 - (2*a'*d'+b'*c')/r'^5) - (1/2)*(e/r^3) := by
    unfold mixedKernel
    ring
  rw [eq]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,show |(-15/8:ℝ)| = 15/8 by norm_num,
    abs_of_pos (by norm_num : (0:ℝ) < 3/4),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [first,second,third,show 0 ≤ L^4 * P * (R^3)⁻¹ by positivity]

end Thomson.Competitor
