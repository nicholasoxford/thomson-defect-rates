module

public import GeoWeightedKernel
public import DyadicGeo
public import StrainSum

@[expose] public section

/-!
# Smooth clearance cutoffs for dyadic averaging

We average the indicator of the outer region with a compactly supported bump.
The clearance itself need only be 1-Lipschitz. The smoothed cutoff is C³ in
the ambient radial extension around each unit point. This extra derivative
lets a metric formed from first derivatives have two continuous derivatives.
-/

noncomputable section
namespace Thomson.DyadicGeo.ShellMix
open SourceKernel Filter Topology MeasureTheory Spherical RoundCenter Set StrainProduct
open scoped RealInnerProductSpace
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem bump_three (r : ℝ) : ContDiff ℝ 3 (bump r) := by
  have h : ContDiff ℝ 3 (positive 6) := by
    simpa using positive_smooth 3 (by decide : 3 < 6)
  exact contDiff_const.mul (h.comp (contDiff_const.sub
    ((contDiff_id.norm_sq ℝ).div_const (r^2))))

theorem ray_three {p : Point} (hp : 0 < ‖p‖) : ContDiffAt ℝ 3 normalizeRay p :=
  ((contDiffAt_id.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul contDiffAt_id

variable {r : ℝ} {d : Point → ℝ} {p : Center}

theorem average_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Point → E} (hy : Integrable (fun q : Center => Y q.val) round) (hr : 0 < r) :
    ContDiff ℝ 3 (SourceKernel.average Y (bump r)) := by
  have yi : Integrable Y source := embedding.integrable_map_iff.mpr hy
  rw [push]
  exact (bump_compact hr).contDiff_convolution_right (n := 3) _ yi.locallyIntegrable (bump_three r)

theorem average_ray_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Point → E} (hy : Integrable (fun q : Center => Y q.val) round) (hr : 0 < r)
    (p : Center) :
    ContDiffAt ℝ 3 (SourceKernel.average Y (bump r) ∘ normalizeRay) p.val :=
  (average_three hy hr).contDiffAt.comp _
    (ray_three (show 0 < ‖p.val‖ by rw [p.property]; exact zero_lt_one))

def mask (d : Point → ℝ) (r : ℝ) : Point → ℝ :=
  {q | 3*r/2 < d q}.indicator (fun _ => 1)

theorem mask_integrable (hd : LipschitzWith 1 d) (r : ℝ) :
    Integrable (fun q : Center => mask d r q.val) round := by
  have m : MeasurableSet {q : Center | 3*r/2 < d q.val} :=
    measurableSet_lt measurable_const (hd.continuous.comp continuous_subtype_val).measurable
  exact (integrable_const (1 : ℝ)).indicator m

theorem mask_range (d : Point → ℝ) (r : ℝ) (q : Point) : mask d r q ∈ Icc (0:ℝ) 1 := by
  by_cases h : q ∈ {x | 3*r/2 < d x}
  · rw [mask, indicator_of_mem h]
    exact ⟨zero_le_one,le_rfl⟩
  · rw [mask, indicator_of_notMem h]
    exact ⟨le_rfl,zero_le_one⟩

def cut (d : Point → ℝ) (r : ℝ) : Point → ℝ :=
  SourceKernel.average (mask d r) (bump (r/4)) ∘ normalizeRay

theorem cut_three (hd : LipschitzWith 1 d) (hr : 0 < r) (p : Center) :
    ContDiffAt ℝ 3 (cut d r) p.val :=
  average_ray_three (mask_integrable hd _) (by positivity) p

theorem cut_eq (d : Point → ℝ) (r : ℝ) (p : Center) :
    cut d r p.val = ∫ q : Center, bump (r/4) (p.val-q.val) * mask d r q.val ∂round := by
  rw [cut,Function.comp_apply,normalizeRay_self p.property]
  rfl

theorem cut_range (d : Point → ℝ) (hr : 0 < r) (top : r ≤ 1) (p : Center) :
    cut d r p.val ∈ Icc (0:ℝ) 1 := by
  have k (q : Center) : 0 ≤ bump (r/4) (p.val-q.val) :=
    mul_nonneg (by positivity) (pow_nonneg (le_max_right _ _) _)
  have c : Continuous (fun q : Center => bump (r/4) (p.val-q.val)) :=
    (bump_smooth _).continuous.comp (continuous_const.sub continuous_subtype_val)
  have n : ∀ q : Center, 0 ≤ bump (r/4) (p.val-q.val) * mask d r q.val :=
    fun q => mul_nonneg (k q) (mask_range _ _ _).1
  rw [cut_eq]
  refine ⟨integral_nonneg n, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ n) (Spherical.integrable c) ?_).trans_eq
    (bump_mass (by positivity) (by linarith) p)
  exact ae_of_all _ fun q => mul_le_of_le_one_right (k q) (mask_range _ _ _).2

theorem cut_zero (hd : LipschitzWith 1 d) (hr : 0 < r)
    (h : d p.val < 5*r/4) : cut d r p.val = 0 := by
  rw [cut_eq]
  refine integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
  change bump (r/4) (p.val-q.val) * mask d r q.val = 0
  by_cases hq : dist p.val q.val ≤ r/4
  · have e : d q.val ≤ d p.val + dist p.val q.val := by
      have b := hd.dist_le_mul p.val q.val
      rw [Real.dist_eq,NNReal.coe_one,one_mul] at b
      linarith only [(abs_le.mp b).1]
    have ne : q.val ∉ {x | 3*r/2 < d x} :=
      show ¬3*r/2 < d q.val by linarith only [h,hq,e]
    rw [mask,indicator_of_notMem ne,mul_zero]
  · rw [(support (by positivity) 0 0 (lt_of_not_ge hq)).1,zero_mul]

theorem cut_one (hd : LipschitzWith 1 d) (hr : 0 < r) (top : r ≤ 1)
    (h : 7*r/4 < d p.val) : cut d r p.val = 1 := by
  rw [cut_eq]
  refine (integral_congr_ae ?_).trans (bump_mass (by positivity : 0 < r/4) (by linarith) p)
  filter_upwards with q
  by_cases hq : dist p.val q.val ≤ r/4
  · have b := hd.dist_le_mul p.val q.val
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at b
    have he : q.val ∈ {x | 3*r/2 < d x} :=
      show 3*r/2 < d q.val by linarith only [(abs_le.mp b).2,h,hq]
    rw [mask,indicator_of_mem he,mul_one]
  · rw [(support (by positivity) 0 0 (lt_of_not_ge hq)).1,zero_mul]

theorem cut_constant {c : ℝ}
    (h : ∀ᶠ q in 𝓝 p.val, ‖q‖ = 1 → cut d r q = c) :
    cut d r =ᶠ[𝓝 p.val] fun _ => c := by
  have hp : 0 < ‖p.val‖ := by rw [p.property]; exact zero_lt_one
  have cont : Tendsto normalizeRay (𝓝 p.val) (𝓝 p.val) := by
    have e := (ray_three hp).continuousAt.tendsto
    rwa [normalizeRay_self p.property] at e
  filter_upwards [cont.eventually h,
    continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with q hq hn
  have eq := hq (normalizeRay_unit hn)
  rw [cut,Function.comp_apply,normalizeRay_self (normalizeRay_unit hn)] at eq
  exact eq

theorem cut_off (hd : LipschitzWith 1 d) (hr : 0 < r)
    (h : d p.val ≤ r) : cut d r =ᶠ[𝓝 p.val] fun _ => 0 := by
  apply cut_constant
  have h' : d p.val < 5*r/4 := by linarith only [h,hr]
  filter_upwards [hd.continuous.continuousAt.eventually (gt_mem_nhds h')] with q hq hq'
  exact cut_zero (p := ⟨q,hq'⟩) hd hr hq

theorem cut_on (hd : LipschitzWith 1 d) (hr : 0 < r) (top : r ≤ 1)
    (h : 2*r ≤ d p.val) : cut d r =ᶠ[𝓝 p.val] fun _ => 1 := by
  apply cut_constant
  have h' : 7*r/4 < d p.val := by linarith only [h,hr]
  filter_upwards [hd.continuous.continuousAt.eventually (lt_mem_nhds h')] with q hq hq'
  exact cut_one (p := ⟨q,hq'⟩) hd hr top hq

private theorem localized_integral {f : Center → ℝ} {B : ℝ} (d : Point → ℝ)
    (hr : 0 < r) (top : r ≤ 1) (p : Center)
    (bound : ∀ q, |f q| ≤ B) (off : ∀ q, r/4 < dist p.val q.val → f q = 0) :
    |∫ q : Center, f q • mask d r q.val ∂round| ≤ B * (r^2/64) := by
  have zero (q : Center) (hq : q ∉ disk p (r/32)) : f q • mask d r q.val = 0 := by
    rw [disk_mem _ _ (by positivity)] at hq
    rw [off q (by linarith only [hq]),zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := B) (measure_lt_top round _) ?_).trans_eq ?_
  · intro q _
    rw [smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mask_range _ _ _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mask_range _ _ _).2).trans (bound _)
  · rw [disk_mass _ (by positivity) (by linarith)]
    ring

theorem cut_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : Point → ℝ}, LipschitzWith 1 d → ∀ {r : ℝ},
      0 < r → r ≤ 1 → ∀ (p : Center) (w v : Point),
      ‖w‖ ≤ 1 → ‖v‖ ≤ 1 → ⟪p.val,w⟫ = 0 → ⟪p.val,v⟫ = 0 →
      |fderiv ℝ (cut d r) p.val v| ≤ C/r ∧
      |fderiv ℝ (fderiv ℝ (cut d r)) p.val w v| ≤ C/r^2 := by
  obtain ⟨C,c,b⟩ := tangent_bounds
  refine ⟨4*C, by positivity, ?_⟩
  intro d hd r hr top p w v nw nv hw hv
  have rp : 0 < r/4 := by positivity
  obtain ⟨e₁,e₂⟩ := derivatives (mask_integrable hd r) (bump_compact rp)
    (bump_smooth _) p.property hv hw
  have B := b rp (by linarith only [top]) p w v nw nv
  rw [cut,e₁,e₂]
  constructor
  · refine (localized_integral d hr top p (fun q => (B q).1)
      (fun _ h => (support rp w v h).2.1)).trans ?_
    field_simp
    linarith only [c]
  · refine (localized_integral d hr top p (fun q => (B q).2)
      (fun _ h => (support rp w v h).2.2)).trans_eq ?_
    field_simp
    norm_num

end Thomson.DyadicGeo.ShellMix

