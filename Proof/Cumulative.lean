module

public import InverseTolerance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Total radial error on arbitrary unit point sets

Integrate the count of failures from zero up to an arbitrary cap.
The hypotheses concern only intermediate tolerances, so that the
errors themselves may be truncated at that cap.
-/
noncomputable section
namespace Thomson.Cumulative
open Real MeasureTheory Set
variable {n : ℕ} {x : Config n} {e : Fin n → ℝ} {a u : ℝ}

private def layer (a r : ℝ) := (Iic (a+r)).indicator (fun _ : ℝ => (1:ℝ))

private theorem layer_integrable (r : ℝ) (hu : 0 ≤ u) :
    IntervalIntegrable (layer a r) volume a (a+u) := by
  have le := le_add_of_nonneg_right (a := a) hu
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le]
  apply IntegrableOn.indicator _ measurableSet_Iic
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp intervalIntegrable_const

private theorem layer_integral {r : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    (∫ t in a..a+u, layer a r t) = min r u := by
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hu)]
  unfold layer
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, smul_eq_mul, mul_one, min_add_add_left,
    add_sub_cancel_left, max_eq_left (le_min hu hr), min_comm]

/-- Area under a lower tail bound on the shifted tolerance interval.
No regularity of the sitewise error rule is required. -/
theorem integrate_tail {c : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (he : ∀ i, 0 ≤ e i)
    (tail : ∀ t : ℝ, 0 < t → t < u →
      c ≤ ((Finset.univ.filter fun i => t ≤ e i).card : ℝ) * (a+t)) :
    c * log ((a+u)/a) ≤ ∑ i, min (e i) u := by
  have le : a ≤ a+u := le_add_of_nonneg_right hu
  have hi : IntervalIntegrable (fun t : ℝ => c * t⁻¹) volume a (a+u) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_id.inv₀ (by
      intro t ht
      rw [uIcc_of_le le] at ht
      exact (ha.trans_le ht.1).ne'))
  have hj (i : Fin n) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (layer a (e i)) volume a (a+u) := layer_integrable _ hu
  have cmp (t : ℝ) (ht : t ∈ Ioo a (a+u)) :
      c * t⁻¹ ≤ ∑ i, layer a (e i) t := by
    have h := tail (t-a) (sub_pos.mpr ht.1) (by linarith only [ht.2])
    rw [add_sub_cancel] at h
    rw [← div_eq_mul_inv, div_le_iff₀ (ha.trans ht.1)]
    simp only [layer, indicator, Set.mem_Iic, ← sub_le_iff_le_add', Finset.sum_boole]
    exact h
  have cmpint := intervalIntegral.integral_mono_on_of_le_Ioo le hi
    (IntervalIntegrable.sum Finset.univ hj) (by simpa only [Finset.sum_apply] using cmp)
  simp_rw [Finset.sum_apply] at cmpint
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le le),
    intervalIntegral.integral_finsetSum hj] at cmpint
  simpa only [layer_integral (he _) hu] using cmpint

/-- Exact finite lower bound for a capped sum. Set U = 1/100000 for
the full interval of tolerances covered by the flux theorem. -/
theorem capped (unit : ∀ i, ‖x i‖ = 1) (hn : 0 < n)
    (small : spacing n ≤ 1/100) (hu : 0 ≤ u) (upper : u ≤ 1/100000)
    (he : ∀ i, 0 ≤ e i)
    (pass : ∀ i t, e i < t → t < u → Radial x t i) :
    (8*π/√3)/10000000 * log (1 + n*u/(8*π/√3)) ≤ ∑ i, min (e i) u := by
  have norm := Flux.normalization hn
  have pos : 0 < spacing n ^ 2 :=
    sq_pos_of_pos (Marking.positive_spacing ⟨0,hn⟩)
  have ratio : 1 + n*u/(8*π/√3) = (spacing n ^ 2 + u) / spacing n ^ 2 := by
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [← norm]
    field_simp
    rw [add_div, div_self pos.ne']
  rw [ratio]
  apply integrate_tail pos hu he
  intro t ht tu
  have ct : exceptions (Radial x t) ≤ (Finset.univ.filter fun i => t ≤ e i).card := by
    refine exempt_iff.mpr ⟨_, le_rfl, ?_⟩
    intro i hi
    exact pass i t (lt_of_not_ge (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))) tu
  have h := Flux.radial_cost unit ht.le (tu.le.trans upper) small
  rw [norm] at h
  exact le_trans (show (8*π/√3)/10000000 ≤ (exceptions (Radial x t):ℝ) * (spacing n^2+t)
      by linarith only [h]) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ct) (by positivity))

private theorem coeff_le : 8*π/√3 ≤ 20 := by
  have root : (8:ℝ)/5 ≤ √3 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  rw [div_le_iff₀ (by positivity)]
  linarith only [root, pi_le_four]

private theorem small_spacing (hn : 200000 ≤ n) : spacing n ≤ 1/100 := by
  have hp : 0 < n := by omega
  have big : (200000:ℝ) ≤ n := by exact_mod_cast hn
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by linarith)
  rw [Flux.normalization hp]
  linarith only [coeff_le, big]

private theorem log_coeff {r : ℝ} (nn : (200000:ℝ) ≤ n)
    (low : 1 + n/2000000 ≤ r) : log (n:ℝ) ≤ 160 * log r := by
  have np : (0:ℝ) < n := by linarith
  have grow : (2000000:ℝ) ≤ r ^ 159 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/10)
      (by linarith only [nn, low] : 11/10 ≤ r) 159)
    norm_num
  have compare : (n:ℝ) ≤ r^160 := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right grow (by linarith : 0 ≤ r), low]
  have lh := Real.log_le_log np compare
  rw [Real.log_pow] at lh
  norm_num at lh
  exact lh

private theorem log_growth (hn : 200000 ≤ n) :
    log (n:ℝ) ≤ 160 * log (1 + n*(1/100000)/(8*π/√3)) := by
  let r : ℝ := 1 + n*(1/100000)/(8*π/√3)
  have nn : (200000:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have low : 1 + n/2000000 ≤ r := by
    unfold r
    refine add_le_add le_rfl ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left coeff_le np.le]
  exact log_coeff nn low

/-- Explicit logarithmic lower bound for any collection of passing
thresholds. Only strict inequalities below the cap are tested. -/
theorem logarithmic (unit : ∀ i, ‖x i‖ = 1) (hn : 200000 ≤ n)
    (he : ∀ i, 0 ≤ e i)
    (pass : ∀ i t, e i < t → t < 1/100000 → Radial x t i) :
    (8*π/√3)/1600000000 * log (n:ℝ) ≤ ∑ i, min (e i) (1/100000) := by
  refine le_trans ?_ (capped unit (by omega) (small_spacing hn) (by norm_num) le_rfl he pass)
  linarith only [mul_le_mul_of_nonneg_left (log_growth hn) (by positivity : 0 ≤ 8*π/√3)]

/-- Untruncated sum for a closed threshold rule. -/
theorem cumulative (unit : ∀ i, ‖x i‖ = 1) (hn : 200000 ≤ n)
    (he : ∀ i, 0 ≤ e i)
    (pass : ∀ i t, e i ≤ t → t ≤ 1/100000 → Radial x t i) :
    (8*π/√3)/1600000000 * log (n:ℝ) ≤ ∑ i, e i :=
  (logarithmic unit hn he (fun i t a b => pass i t a.le b.le)).trans
    (Finset.sum_le_sum (fun _ _ => min_le_left _ _))

/-- Intrinsic threshold of the six-nearest-chord test truncated at
10⁻⁵. Including the cap in the defining set ensures a finite value
even for a site that fails at every tolerance up to the cap. -/
def error (x : Config n) (i : Fin n) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (Radial x t i ∨ 1/100000 ≤ t)}

private theorem possible (x : Config n) (i : Fin n) :
    {t : ℝ | 0 ≤ t ∧ (Radial x t i ∨ 1/100000 ≤ t)}.Nonempty :=
  ⟨1/100000, by norm_num, Or.inr le_rfl⟩

theorem error_nonneg (x : Config n) (i : Fin n) : 0 ≤ error x i :=
  le_csInf (possible x i) (fun _ ht => ht.1)

theorem error_le (x : Config n) (i : Fin n) : error x i ≤ 1/100000 :=
  csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨by norm_num, Or.inr le_rfl⟩

theorem error_le_of_radial {i : Fin n} {t : ℝ} (h : 0 ≤ t) (ht : Radial x t i) :
    error x i ≤ t :=
  csInf_le ⟨0, fun _ hu => hu.1⟩ ⟨h, Or.inl ht⟩

theorem radial_of_error_lt {i : Fin n} {t : ℝ}
    (lt : error x i < t) (top : t ≤ 1/100000) : Radial x t i := by
  obtain ⟨s, ⟨_, choice⟩, st⟩ := exists_lt_of_csInf_lt (possible x i) lt
  have old := choice.resolve_right (not_le.mpr (st.trans_le top))
  constructor
  · exact fun j ne => (mul_le_mul_of_nonneg_right (sub_le_sub_left st.le 1)
      (spacing_nonneg n)).trans (old.1 j ne)
  obtain ⟨y, inj, bound⟩ := old.2
  exact ⟨y, inj, fun j => ⟨(bound j).1, (bound j).2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [st]) (spacing_nonneg n))⟩⟩

/-- No error thresholds or extra mesh assumptions are required. -/
theorem error_sum (unit : ∀ i, ‖x i‖ = 1) (hn : 200000 ≤ n) :
    (8*π/√3)/1600000000 * log (n:ℝ) ≤ ∑ i, error x i := by
  have h := logarithmic unit hn (error_nonneg x)
    (fun _ _ lt top => radial_of_error_lt lt top.le)
  simpa only [min_eq_left (error_le x _)] using h

/-- The acceptance set is closed, including exact ties at the sixth site. -/
theorem closed_radial (x : Config n) (i : Fin n) : IsClosed {t | Radial x t i} := by
  unfold Radial
  rw [ofPred_and]
  apply IsClosed.inter
  · simp only [ofPred_forall]
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    exact isClosed_le (by fun_prop) continuous_const
  rw [ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro y
  rw [ofPred_and]
  apply IsClosed.inter isClosed_const
  rw [ofPred_forall]
  apply isClosed_iInter
  intro j
  rw [ofPred_and]
  exact isClosed_const.inter (isClosed_le continuous_const (by fun_prop))

/-- Below the cap these are exact thresholds, even at equality. -/
theorem error_iff {i : Fin n} {t : ℝ} (nonneg : 0 ≤ t) (top : t < 1/100000) :
    error x i ≤ t ↔ Radial x t i := by
  refine ⟨fun below => ?_, error_le_of_radial nonneg⟩
  rcases below.eq_or_lt with h | h
  · have closed : IsClosed {s : ℝ | 0 ≤ s ∧ (Radial x s i ∨ 1/100000 ≤ s)} := by
      rw [ofPred_and, ofPred_or]
      exact isClosed_Ici.inter ((closed_radial x i).union isClosed_Ici)
    have hh : 0 ≤ error x i ∧ (Radial x (error x i) i ∨ 1/100000 ≤ error x i) :=
      closed.csInf_mem (possible x i) ⟨0, fun _ hu => hu.1⟩
    rw [h] at hh
    exact hh.2.resolve_right (not_le.mpr top)
  exact radial_of_error_lt h top.le

theorem error_sum_capped (unit : ∀ i, ‖x i‖ = 1) (hn : 0 < n)
    (small : spacing n ≤ 1/100) (hu : 0 ≤ u) (upper : u ≤ 1/100000) :
    (8*π/√3)/10000000 * log (1 + n*u/(8*π/√3)) ≤ ∑ i, min (error x i) u :=
  capped unit hn small hu upper (error_nonneg x)
    (fun _ _ lt top => radial_of_error_lt lt (top.le.trans upper))

end Thomson.Cumulative
