module

public import GeoDiskMoment
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set Metric
open scoped Topology NNReal

local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

variable {W : Plane → ℝ} {Y : Plane → Plane}

def diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (a : Plane) (t : ℝ) (x : Plane) := t⁻¹ • (f (x + t • a) - f x)

def circulation (Y : Plane → Plane) (a : Plane) (t : ℝ) (x : Plane) : ℝ :=
  det (Y x) (diff Y a t x)

theorem diff_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : Continuous f) (a : Plane) (t : ℝ) :
    Continuous (diff f a t) := by
  unfold diff
  exact continuous_const.smul ((hf.comp (continuous_add_const _)).sub hf)

theorem circulation_cont (hY : Continuous Y) (a : Plane) (t : ℝ) :
    Continuous (circulation Y a t) := by
  have h := diff_cont hY a t
  exact (hY.fst.mul h.snd).sub (hY.snd.mul h.fst)

theorem discrete_curl (Y : Plane → Plane) (a b : Plane) (t : ℝ) (x : Plane) :
    det (diff Y a t x - diff Y b t x) (diff Y (a+b) t x) =
      diff (circulation Y b t) a t x - diff (circulation Y a t) b t x := by
  have same : x + t • b + t • a = x + t • a + t • b := add_right_comm _ _ _
  simp only [diff, circulation, det, smul_add, ← add_assoc, same, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem discrete_parts {f : Plane → ℝ} (hW : Continuous W) (hc : HasCompactSupport W)
    (hf : Continuous f) (a : Plane) (t : ℝ) :
    (∫ x, W x * diff f a t x) = ∫ x, diff W (-a) t x * f x := by
  have shift : (∫ x, W x * f (x + t • a)) = ∫ x, W (x + t • (-a)) * f x := by
    rw [← integral_add_right_eq_self _ (t • (-a))]
    simp
  have I₀ : Integrable (fun x => W x * f x) :=
    (hW.mul hf).integrable_of_hasCompactSupport hc.mul_right
  have I₁ : Integrable (fun x => W x * f (x + t • a)) :=
    (hW.mul (hf.comp (continuous_add_const _))).integrable_of_hasCompactSupport hc.mul_right
  have I₂ : Integrable (fun x => W (x + t • (-a)) * f x) :=
    ((hW.comp (continuous_add_const _)).mul hf).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.addRight (t • (-a)))).mul_right
  have move (u v w : ℝ) : u * (t⁻¹ * (v - w)) = t⁻¹ * (u * v - u * w) := by ring
  simp only [diff, smul_eq_mul, move]
  simp_rw [mul_assoc t⁻¹, _root_.sub_mul]
  rw [integral_const_mul, integral_const_mul, integral_sub I₁ I₀, integral_sub I₂ I₀, shift]

theorem discrete_green (hW : Continuous W) (hc : HasCompactSupport W) (hY : Continuous Y)
    (a b : Plane) (t : ℝ) :
    (∫ x, W x * det (diff Y a t x - diff Y b t x) (diff Y (a+b) t x)) =
      (∫ x, diff W (-a) t x * circulation Y b t x) -
      (∫ x, diff W (-b) t x * circulation Y a t x) := by
  have I (u v : Plane) : Integrable (fun x => W x * diff (circulation Y v t) u t x) :=
    (hW.mul (diff_cont (circulation_cont hY v t) u t)).integrable_of_hasCompactSupport hc.mul_right
  simp only [discrete_curl, mul_sub]
  rw [integral_sub (I a b) (I b a), discrete_parts hW hc (circulation_cont hY b t),
    discrete_parts hW hc (circulation_cont hY a t)]

variable {C K : ℝ≥0}

theorem diff_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : LipschitzWith C f) (a : Plane) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖diff f a t x‖ ≤ C * ‖a‖ := by
  rw [diff, norm_smul]
  refine (mul_le_mul_of_nonneg_left (hf.norm_sub_le _ _) (norm_nonneg _)).trans ?_
  simp [field, norm_smul, abs_of_nonneg ht.le]

theorem det_norm (u v : Plane) : ‖det u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add
      (mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem det_tendsto {f g : ℝ → Plane} {u v : Plane}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 u)) (hg : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t => det (f t) (g t)) (𝓝[>] 0) (𝓝 (det u v)) :=
  (hf.fst_nhds.mul hg.snd_nhds).sub (hf.snd_nhds.mul hg.fst_nhds)

private theorem dominated {F : ℝ → Plane → ℝ} {f bound : Plane → ℝ}
    (c : ∀ t, Continuous (F t)) (ib : Integrable bound)
    (b : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, ‖F t x‖ ≤ bound x)
    (lim : ∀ᵐ x, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (f x))) :
    Integrable f ∧ Tendsto (fun t => ∫ x, F t x) (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
  have h (t : ℝ) : AEStronglyMeasurable (F t) := (c t).aestronglyMeasurable
  constructor
  · apply ib.mono' (aestronglyMeasurable_of_tendsto_ae _ h lim)
    filter_upwards [lim] with x hx
    exact le_of_tendsto hx.norm (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact b t ht x)
  · apply tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall h) _ ib lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact Eventually.of_forall (b t ht)

def jac (Y : Plane → Plane) (a b x : Plane) :=
  det (fderiv ℝ Y x a) (fderiv ℝ Y x b)

theorem area_limit (hW : Continuous W) (hc : HasCompactSupport W) (hY : LipschitzWith K Y)
    (a b : Plane) :
    Integrable (fun x => W x * (2 * jac Y a b x)) ∧
    Tendsto (fun t => ∫ x, W x * det (diff Y a t x - diff Y b t x) (diff Y (a+b) t x))
      (𝓝[>] 0) (𝓝 (∫ x, W x * (2 * jac Y a b x))) := by
  let M : ℝ := 2 * (K * ‖a‖ + K * ‖b‖) * (K * ‖a+b‖)
  refine dominated ?_ ((hW.integrable_of_hasCompactSupport hc).norm.mul_const M) ?_ ?_
  · intro t
    have h₁ := (diff_cont hY.continuous a t).sub (diff_cont hY.continuous b t)
    have h₂ := diff_cont hY.continuous (a+b) t
    exact hW.mul ((h₁.fst.mul h₂.snd).sub (h₁.snd.mul h₂.fst))
  · intro t ht x
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((det_norm _ _).trans ?_) (norm_nonneg _)
    have h₁ := (norm_sub_le _ _).trans
      (add_le_add (diff_norm hY a ht.1 x) (diff_norm hY b ht.1 x))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ zero_le_two) (diff_norm hY _ ht.1 x)
      (norm_nonneg _) (by positivity)
  · filter_upwards [hY.ae_differentiableAt (μ := volume)] with x hx
    have d (v : Plane) : Tendsto (fun t => diff Y v t x) (𝓝[>] 0) (𝓝 (fderiv ℝ Y x v)) :=
      (hx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    have e : det (fderiv ℝ Y x a - fderiv ℝ Y x b) (fderiv ℝ Y x (a+b)) =
        2 * jac Y a b x := by
      simp only [jac, det, map_add, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [← e]
    exact tendsto_const_nhds.mul (det_tendsto ((d a).sub (d b)) (d (a+b)))

def flux (W : Plane → ℝ) (Y : Plane → Plane) (a b x : Plane) :=
  fderiv ℝ W x a * det (Y x) (fderiv ℝ Y x b)

theorem flux_limit (hW : LipschitzWith C W) (hc : HasCompactSupport W)
    (hY : LipschitzWith K Y) (a b : Plane) :
    Integrable (flux W Y a b) ∧
    Tendsto (fun t => ∫ x, diff W a t x * circulation Y b t x)
      (𝓝[>] 0) (𝓝 (∫ x, flux W Y a b x)) := by
  let S := cthickening ‖a‖ (tsupport W)
  have sc : IsCompact S := IsCompact.cthickening hc
  let M : Plane → ℝ := fun x => C * ‖a‖ * (2 * ‖Y x‖ * (K * ‖b‖))
  have mi : Integrable (S.indicator M) := by
    rw [integrable_indicator_iff sc.measurableSet]
    exact ContinuousOn.integrableOn_compact sc
      (continuous_const.mul ((continuous_const.mul hY.continuous.norm).mul continuous_const)).continuousOn
  refine dominated ?_ mi ?_ ?_
  · intro t
    exact (diff_cont hW.continuous a t).mul (circulation_cont hY.continuous b t)
  · intro t ht x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, norm_mul]
      refine mul_le_mul (diff_norm hW a ht.1 x) ((det_norm _ _).trans ?_)
        (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (diff_norm hY b ht.1 x) (by positivity)
    · have h₀ : W x = 0 := by
        rw [← Function.notMem_support]
        contrapose hx
        exact self_subset_cthickening _ (subset_tsupport _ hx)
      have h₁ : W (x + t • a) = 0 := by
        rw [← Function.notMem_support]
        contrapose hx
        apply mem_cthickening_of_dist_le _ _ ‖a‖ (tsupport W) (subset_tsupport _ hx)
        simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1.le]
        exact mul_le_of_le_one_left (norm_nonneg a) ht.2
      simp only [indicator_of_notMem hx, diff, h₀, h₁, sub_self, smul_zero, zero_mul, norm_zero,
        le_refl]
  · filter_upwards [hY.ae_differentiableAt (μ := volume), hW.ae_differentiableAt (μ := volume)]
      with x hx hw
    have d : Tendsto (fun t => diff Y b t x) (𝓝[>] 0) (𝓝 (fderiv ℝ Y x b)) :=
      (hx.hasFDerivAt.hasLineDerivAt b).tendsto_slope_zero_right
    exact (hw.hasFDerivAt.hasLineDerivAt a).tendsto_slope_zero_right.mul
      (det_tendsto tendsto_const_nhds d)

theorem green (hW : LipschitzWith C W) (hc : HasCompactSupport W)
    (hY : LipschitzWith K Y) (a b : Plane) :
    Integrable (fun x => W x * (2 * jac Y a b x)) ∧
    Integrable (fun x => flux W Y (-a) b x - flux W Y (-b) a x) ∧
    (∫ x, W x * (2 * jac Y a b x)) =
      ∫ x, flux W Y (-a) b x - flux W Y (-b) a x := by
  obtain ⟨ia, ha⟩ := area_limit hW.continuous hc hY a b
  obtain ⟨ib, hb⟩ := flux_limit hW hc hY (-a) b
  obtain ⟨ic, hd⟩ := flux_limit hW hc hY (-b) a
  refine ⟨ia, ib.sub ic, ?_⟩
  rw [integral_sub ib ic]
  simp_rw [discrete_green hW.continuous hc hY.continuous] at ha
  exact tendsto_nhds_unique ha (hb.sub hd)

end Thomson.DyadicGeo.DiskMoment.Green

