module

public import CapEnergy

@[expose] public section

/-!
# Nonnegative Legendre coefficients give a convergent kernel expansion

For a continuous profile the nonnegativity of its Legendre integrals
forces a nonnegative value at 1. The proof uses positive powers of
1 + height and concentration in caps. Subtracting finitely many modes
then bounds every partial coefficient sum by the diagonal value. This
step uses the addition and orthogonality data of Spherical.Modes.
-/
noncomputable section
namespace Thomson.AnalyticEnergy
open MeasureTheory Real Set Legendre RoundCenter Spherical Filter Topology
attribute [local instance] sphMeas sphBor

variable {z : Center}

/-- Multiplication by one plus height preserves nonnegative Legendre
moments, by the three-term recurrence with positive multipliers. -/
theorem positive_powers {f : Center → ℝ} (hf : Continuous f)
    (hm : ∀ j, 0 ≤ ∫ x, L j (height z x) * f x ∂round) (k j : ℕ) :
    0 ≤ ∫ x, L j (height z x) * ((1 + height z x)^k * f x) ∂round := by
  induction k generalizing j with
  | zero => simpa using hm j
  | succ k ih =>
    let g := fun x => (1 + height z x)^k * f x
    have hg : Continuous g := ((continuous_const.add (height_cont z)).pow k).mul hf
    have gi (m : ℕ) : Integrable (fun x => L m (height z x) * g x) round :=
      integrable (((continuous_L m).comp (height_cont z)).mul hg)
    have pos (m : ℕ) : 0 ≤ ∫ x, L m (height z x) * g x ∂round := ih m
    cases j with
    | zero =>
      have eq (x : Center) : L 0 (height z x) * ((1 + height z x)^(k+1) * f x) =
          L 0 (height z x) * g x + L 1 (height z x) * g x := by
        unfold g
        simp only [L, pow_succ]
        ring
      simp_rw [eq]
      rw [integral_add (gi 0) (gi 1)]
      exact add_nonneg (pos 0) (pos 1)
    | succ j =>
      let a := ((j:ℝ)+2)/(2*j+3)
      let b := ((j:ℝ)+1)/(2*j+3)
      have eq (x : Center) : L (j+1) (height z x) * ((1 + height z x)^(k+1) * f x) =
          L (j+1) (height z x) * g x + (a * (L (j+2) (height z x) * g x) +
          b * (L j (height z x) * g x)) := by
        have eq := mul_L j (height z x)
        change height z x * L (j+1) (height z x) =
          a * L (j+2) (height z x) + b * L j (height z x) at eq
        rw [pow_succ']
        unfold g
        linear_combination ((1+height z x)^k * f x) * eq
      simp_rw [eq]
      erw [integral_add (gi (j+1)) (((gi (j+2)).const_mul a).add ((gi j).const_mul b)),
        integral_add ((gi (j+2)).const_mul a) ((gi j).const_mul b),
        integral_const_mul, integral_const_mul]
      exact add_nonneg (pos _) (add_nonneg
        (mul_nonneg (by unfold a; positivity) (pos _))
        (mul_nonneg (by unfold b; positivity) (pos _)))

/-- Test a continuous zonal profile at the pole, with no series assumption. -/
theorem at_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hm : ∀ j, 0 ≤ ∫ x, L j (height z x) * f (height z x) ∂round) :
    0 ≤ f 1 := by
  by_contra! neg
  let ε := -f 1 / 2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨δ, hd, near⟩ := Metric.continuousWithinAt_iff.mp
    (hf 1 (by norm_num)) ε he
  let a := max 0 (1 - δ/2)
  let b := (a+1)/2
  have ha : 0 ≤ a := le_max_left _ _
  have h₁ : a < 1 := max_lt (by norm_num) (by linarith)
  have h₂ : 1-δ < a := lt_of_lt_of_le (by linarith : 1-δ < 1-δ/2) (le_max_right _ _)
  have hab : a < b := by unfold b; linarith
  have hb : b < 1 := by unfold b; linarith
  have bp : 0 < 1+b := by linarith
  have local_neg (x : Center) (hx : a < height z x) : f (height z x) ≤ -ε := by
    have range := height_bounds z x
    have bound := near range (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith only [range.2, hx, hd, h₂])
    rw [Real.dist_eq, abs_lt] at bound
    unfold ε at *
    linarith only [bound.2]
  obtain ⟨K,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have kp : 0 < K := by
    have hi := bound 1 (by norm_num)
    rw [Real.norm_eq_abs] at hi
    exact (abs_pos.mpr neg.ne).trans_le hi
  have mass : 0 < (1-b)/2 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos mass he) kp)
    ((div_lt_one bp).mpr (show 1+a < 1+b by linarith))
  rw [div_pow, div_lt_div_iff₀ (pow_pos bp k) kp] at hk
  let A := (1+a)^k * K
  let B := (1+b)^k * ε
  have ap : 0 ≤ A := by unfold A; positivity
  have cont : Continuous (fun x => f (height z x)) :=
    hf.comp_continuous (height_cont z) (height_bounds z)
  have lower := positive_powers (z := z) cont hm k 0
  simp only [L, one_mul] at lower
  have ms := slice_meas z b
  have ib : Integrable ((slice z b).indicator (fun _ => B)) round :=
    (integrable_const B).indicator ms
  have hi : Integrable (fun x => (1 + height z x)^k * f (height z x)) round :=
    integrable (((continuous_const.add (height_cont z)).pow k).mul cont)
  have upper := integral_mono hi ((integrable_const A).sub ib) (by
    intro x
    change (1 + height z x)^k * f (height z x) ≤ A - (slice z b).indicator (fun _ => B) x
    have nonneg : 0 ≤ 1 + height z x := by linarith only [(height_bounds z x).1]
    by_cases inCap : x ∈ slice z b
    · rw [indicator_of_mem inCap]
      change b ≤ height z x at inCap
      have upper := mul_le_mul_of_nonneg_left (local_neg x (hab.trans_le inCap))
        (pow_nonneg nonneg k)
      have lb := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ bp.le (add_le_add_right inCap 1) k) he.le
      unfold B
      linarith only [ap, upper, lb]
    · rw [indicator_of_notMem inCap, sub_zero]
      by_cases close : a < height z x
      · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg nonneg k)
          ((local_neg x close).trans (neg_nonpos.mpr he.le))).trans ap
      · have fx := bound _ (height_bounds z x)
        rw [Real.norm_eq_abs] at fx
        exact (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) fx)
          (pow_nonneg nonneg k)).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ nonneg (add_le_add_right (le_of_not_gt close) 1) k) kp.le))
  change _ ≤ (∫ x, A - (slice z b).indicator (fun _ => B) x ∂round) at upper
  rw [integral_sub (integrable_const A) ib, integral_const, probReal_univ,
    one_smul, integral_indicator ms, setIntegral_const, smul_eq_mul,
    closed_mass z.property (by linarith : -1 ≤ b) hb.le] at upper
  unfold A B at upper
  linarith only [lower,upper,hk]

/-- The bound on all of [-1,1] follows from contraction of the two
angular recurrence coordinates as the degree increases. -/
theorem abs_L (j : ℕ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : |L j t| ≤ 1 := by
  obtain ⟨u, _, rfl⟩ := Real.surjOn_cos ht
  have step (i : ℕ) :
      (P (i+1) u)^2 + (V (i+1) u / ((i:ℝ)+1))^2 =
        (P i u)^2 + (V i u / ((i:ℝ)+1))^2 := by
    rw [P_next,V_next]
    field_simp
    linear_combination (((i:ℝ)+1)^2 * (P i u)^2 + (V i u)^2) * sin_sq_add_cos_sq u
  have energy (i : ℕ) : (P i u)^2 + (V i u / (i:ℝ))^2 ≤ 1 := by
    induction i with
    | zero => simp [P,V,pair]
    | succ i ih =>
      rw [Nat.cast_succ, step]
      cases i with
      | zero => simp [P,V,pair]
      | succ k =>
        apply le_trans _ ih
        apply add_le_add le_rfl
        rw [div_pow, div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2)
  rw [L_cos, ← sq_le_one_iff_abs_le_one]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (energy j)

/-- Zonal uniqueness, including the endpoints. A nonzero value would
give a fixed sign throughout a band of positive probability. -/
private theorem no_positive {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hm : ∀ j, (∫ x, L j (height z x) * f (height z x) ∂round) = 0)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : f t ≤ 0 := by
  by_contra! pos
  have hp := half_pos pos
  obtain ⟨δ,hd,near⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) _ hp
  let a := max (-1) (t-δ/2)
  let b := min 1 (t+δ/2)
  have ab : a < b := by
    apply max_lt <;> apply lt_min <;> linarith only [ht.1,ht.2,hd]
  have al : -1 ≤ a := le_max_left _ _
  have bu : b ≤ 1 := min_le_left _ _
  have sub : slice z b ⊆ slice z a := fun _ hx => ab.le.trans hx
  have mass : 0 < round.real (slice z a \ slice z b) := by
    rw [measureReal_sdiff sub (slice_meas z b),
      closed_mass z.property al (ab.le.trans bu),
      closed_mass z.property (al.trans ab.le) bu]
    linarith
  have cont : Continuous (fun x => f (height z x)) :=
    hf.comp_continuous (height_cont z) (height_bounds z)
  have comp := setIntegral_mono_on (integrable_const (f t / 2)).integrableOn
    (integrable (μ := round) cont).integrableOn ((slice_meas z a).diff (slice_meas z b)) (by
      intro x hx
      have lower : t-δ/2 ≤ height z x := (le_max_right _ _).trans hx.1
      have upper : height z x < t+δ/2 :=
        (lt_of_not_ge (show ¬ b ≤ height z x from hx.2)).trans_le (min_le_right _ _)
      have local_pos := near (height_bounds z x) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith only [lower,upper,hd])
      rw [Real.dist_eq, abs_lt] at local_pos
      linarith only [local_pos.1])
  rw [setIntegral_const, smul_eq_mul, setIntegral_sdiff (slice_meas z b)
    (integrable (μ := round) cont).integrableOn sub,
    moments_slice cont hm, moments_slice cont hm, sub_zero] at comp
  exact (mul_pos mass hp).not_ge comp

theorem moments_unique {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hm : ∀ j, (∫ x, L j (height z x) * f (height z x) ∂round) = 0)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : f t = 0 := by
  refine le_antisymm (no_positive hf hm ht) ?_
  have hn := no_positive (z := z) (f := fun t => - f t) hf.neg
    (fun j => by simp_rw [mul_neg, integral_neg, hm j, neg_zero]) ht
  exact neg_nonpos.mp hn

/-- Legendre coefficient for a zonal kernel in probability normalization. -/
def coeff (z : Center) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (2*(j:ℝ)+1) * ∫ x, L j (height z x) * f (height z x) ∂round

variable {ι : Type} [DecidableEq ι] (A : Modes ι) {f : ℝ → ℝ} {b : ℕ → ℝ}

include A in
private theorem normalized_term (z : Center) (j k : ℕ) (d : ℝ) :
    (2*(j:ℝ)+1) * (∫ x, L j (height z x) * (d * L k (height z x)) ∂round) =
      if k = j then d else 0 := by
  simp_rw [mul_left_comm (L j _) d]
  rw [integral_const_mul, mul_left_comm _ d, A.kernel_kernel]
  split <;> simp

include A in
/-- Every partial coefficient sum is controlled by the pole value. -/
theorem partial_bound (hf : ContinuousOn f (Icc (-1) 1)) (hp : ∀ j, 0 ≤ b j)
    (hc : ∀ j, coeff z f j = b j) (s : Finset ℕ) : ∑ k ∈ s, b k ≤ f 1 := by
  let g := fun t => f t - ∑ k ∈ s, b k * L k t
  have gc : ContinuousOn g (Icc (-1) 1) :=
    hf.sub (continuous_finsetSum s fun k _ => continuous_const.mul (continuous_L k)).continuousOn
  have nonneg : 0 ≤ g 1 := by
    apply at_one (z := z) gc
    intro j
    have head : Integrable (fun x => L j (height z x) * f (height z x)) round :=
      integrable (((continuous_L j).comp (height_cont z)).mul
        (hf.comp_continuous (height_cont z) (height_bounds z)))
    have ik (k : ℕ) : Integrable (fun x => L j (height z x) * (b k * L k (height z x))) round :=
      integrable (((continuous_L j).comp (height_cont z)).mul
        (continuous_const.mul ((continuous_L k).comp (height_cont z))))
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*(j:ℝ)+1)
    simp only [g, mul_sub, Finset.mul_sum]
    rw [integral_sub head (integrable_finsetSum s (fun k _ => ik k)),
      integral_finsetSum s (fun k _ => ik k), mul_sub, Finset.mul_sum]
    simp_rw [normalized_term A, Finset.sum_ite_eq']
    change 0 ≤ coeff z f j - _
    rw [hc j]
    split <;> simp [hp]
  simpa only [g, L_one, mul_one, sub_nonneg] using nonneg

include A in
/-- Nonnegative Legendre coefficients reconstruct every continuous
profile, even at the endpoints, with an absolutely summable majorant. -/
theorem reconstruction (hf : ContinuousOn f (Icc (-1) 1)) (hp : ∀ j, 0 ≤ b j)
    (hc : ∀ j, coeff z f j = b j) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    HasSum (fun k => b k * L k t) (f t) := by
  have hs : Summable b := summable_of_sum_le hp (partial_bound A hf hp hc)
  have aux (k : ℕ) (s : ℝ) (h : s ∈ Icc (-1:ℝ) 1) : ‖b k * L k s‖ ≤ b k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp k)]
    exact mul_le_of_le_one_right (hp k) (abs_L k h)
  let g := fun s => ∑' k, b k * L k s
  have cont : ContinuousOn g (Icc (-1) 1) :=
    continuousOn_tsum (fun k => (continuous_const.mul (continuous_L k)).continuousOn) hs aux
  have van (j : ℕ) : (∫ x, L j (height z x) *
      (f (height z x) - g (height z x)) ∂round) = 0 := by
    let T := fun k x => L j (height z x) * (b k * L k (height z x))
    have ci {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (-1) 1)) :
        Integrable (fun x => L j (height z x) * u (height z x)) round :=
      integrable (((continuous_L j).comp (height_cont z)).mul
        (hu.comp_continuous (height_cont z) (height_bounds z)))
    have hi (k : ℕ) : Integrable (T k) round :=
      ci (u := fun t => b k * L k t) (continuous_const.mul (continuous_L k)).continuousOn
    have hsum : Summable (fun k => ∫ x, ‖T k x‖ ∂round) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) ?_ hs
      intro k
      have cmp := integral_mono (hi k).norm (integrable_const (b k)) (by
        intro x
        change ‖L j (height z x) * (b k * L k (height z x))‖ ≤ b k
        rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_L j (height_bounds z x))).trans
          (aux k _ (height_bounds z x)))
      simpa using cmp
    simp only [mul_sub]
    rw [integral_sub (ci hf) (ci cont), sub_eq_zero]
    apply mul_left_cancel₀ (show 2*(j:ℝ)+1 ≠ 0 by positivity)
    change coeff z f j = _
    have he (x : Center) : L j (height z x) * g (height z x) = ∑' k, T k x :=
      tsum_mul_left.symm
    simp_rw [hc j, he]
    rw [← integral_tsum_of_summable_integral_norm hi hsum, ← tsum_mul_left]
    simp only [T, normalized_term A, tsum_ite_eq]
  have eq := moments_unique (z := z) (f := fun s => f s - g s) (hf.sub cont) van ht
  rw [sub_eq_zero.mp eq]
  exact (Summable.of_norm_bounded hs (fun k => aux k t ht)).hasSum

end Thomson.AnalyticEnergy
