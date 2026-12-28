module

public import GeoGreenDisk

@[expose] public section

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set Metric
open scoped Topology NNReal

local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

variable {R : ℝ} {K : ℝ≥0} {Y : Plane → Plane}

theorem disk_mass (R : ℝ) : (disk R).real univ = ∫ x, weight R x := by
  simpa using disk_integral R (fun _ => 1)

theorem disk_mass_pos (hR : 0 < R) : 0 < (disk R).real univ := by
  rw [disk_mass]
  apply (weight_cont R).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (weight_compact R) (weight_nonneg R) (x := (0 : Plane))
  simp [weight, sq, max_eq_left (sq_nonneg R), hR.ne']

theorem weight_le (R : ℝ) (x : Plane) : weight R x ≤ 1 := by
  rcases eq_or_ne R 0 with rfl | h
  · simp [weight]
  unfold weight
  rw [div_le_iff₀ (sq_pos_of_ne_zero h), one_mul]
  exact max_le (sub_le_self _ (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)

theorem disk_odd {f : Plane → ℝ} (hf : ∀ x, f (-x) = - f x) (R : ℝ) :
    (∫ x, f x ∂disk R) = 0 := by
  rw [disk_integral]
  have h := integral_neg_eq_self (μ := volume) (fun x => weight R x * f x)
  have ws (x : Plane) : weight R (-x) = weight R x := by simp [weight, sq]
  simp only [ws, hf, mul_neg, integral_neg] at h
  linarith only [h]

theorem centered_id (R : ℝ) : moment (disk R) (fun _ => 1) id = 0 := by
  ext <;> simp only [moment, one_mul, id_eq, Prod.fst_zero, Prod.snd_zero]
  · exact disk_odd (fun x => Prod.fst_neg x) R
  · exact disk_odd (fun x => Prod.snd_neg x) R

theorem disk_moments (hy : LipschitzOnWith K Y {x : Plane | sq x < R ^ 2}) :
    Moments (disk R) (fun _ => 1) Y := by
  obtain ⟨Z, hz, he⟩ := hy.extend_finite_dimension
  have aux (f : Plane → ℝ) (hf : Continuous f) : Integrable (fun x => f (Y x)) (disk R) := by
    have i : Integrable (fun x => f (Z x)) (disk R) := disk_integrable.mpr
      (((weight_cont R).mul (hf.comp hz.continuous)).integrable_of_hasCompactSupport
        (weight_compact R).mul_right)
    exact i.congr ((disk_inside R).mono fun _ hx => congrArg f (he hx).symm)
  refine ⟨integrable_const _, ?_, ?_, ?_⟩ <;> simp only [one_mul]
  · exact aux Prod.fst continuous_fst
  · exact aux Prod.snd continuous_snd
  · exact aux sq cont_sq

def bary (R : ℝ) (Y : Plane → Plane) : Plane :=
  ((disk R).real univ)⁻¹ • moment (disk R) (fun _ => 1) Y

def shift (R : ℝ) (Y : Plane → Plane) (x : Plane) := Y x - bary R Y

theorem shift_lip (hy : LipschitzOnWith K Y {x : Plane | sq x < R ^ 2}) :
    LipschitzOnWith K (shift R Y) {x : Plane | sq x < R ^ 2} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy'
  rw [shift, shift, dist_sub_right]
  exact hy.dist_le_mul x hx y hy'

theorem shift_centered (hR : 0 < R) (hy : LipschitzOnWith K Y {x : Plane | sq x < R ^ 2}) :
    moment (disk R) (fun _ => 1) (shift R Y) = 0 := by
  obtain ⟨_, h₁, h₂, _⟩ := disk_moments hy
  simp only [one_mul] at h₁ h₂
  have e (g : Plane → ℝ) (hg : Integrable g (disk R)) :
      (∫ x, g x - ((disk R).real univ)⁻¹ * (∫ y, g y ∂disk R) ∂disk R) = 0 := by
    rw [integral_sub hg (integrable_const _), integral_const, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (disk_mass_pos hR).ne', one_mul, sub_self]
  apply Prod.ext
  · simp only [moment, one_mul, Prod.fst_zero, shift, Prod.fst_sub, bary, Prod.smul_fst, smul_eq_mul]
    exact e _ h₁
  · simp only [moment, one_mul, Prod.snd_zero, shift, Prod.snd_sub, bary, Prod.smul_snd, smul_eq_mul]
    exact e _ h₂

theorem shift_pair (R : ℝ) (Y : Plane → Plane) : pair (shift R Y) = pair Y := by
  funext z
  simp only [pair, shift, sub_sub_sub_cancel_right]

theorem shifted_area {δ : Plane → ℝ}
    (hy : LipschitzOnWith K Y {x : Plane | sq x < R ^ 2})
    (hi : Integrable δ (disk R))
    (hd : ∀ᵐ x ∂disk R, 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂disk R, sq (speed Y x) ≤ (1 + δ x) * sq x) :
    WeightedArea (disk R) R id (shift R Y) (speed (shift R Y)) (area (shift R Y)) δ := by
  have hs (x : Plane) : fderiv ℝ (shift R Y) x = fderiv ℝ Y x :=
    fderiv_sub_const (𝕜 := ℝ) (f := Y) (bary R Y)
  apply weighted_area (shift_lip hy) hi
  · simpa only [area, jac, hs] using hd
  · simpa only [speed, hs] using hv

theorem signed_pair {δ : Plane → ℝ}
    (hR : 0 < R)
    (hy : LipschitzOnWith K Y {x : Plane | sq x < R ^ 2})
    (hi : Integrable δ (disk R))
    (hd : ∀ᵐ x ∂disk R, 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂disk R, sq (speed Y x) ≤ (1 + δ x) * sq x) :
    -(2 * (disk R).real univ * (R ^ 2 * ∫ x, δ x ∂disk R)) ≤
      ∫ z, pair Y z - pair id z ∂(disk R).prod (disk R) := by
  have h := pair_lower (shifted_area hy hi hd hv)
    (disk_moments LipschitzWith.id.lipschitzOnWith) (disk_moments (shift_lip hy))
    (centered_id R) (shift_centered hR hy)
  rwa [shift_pair] at h

theorem absolute_pair {δ : Plane → ℝ} {I : ℝ}
    (hR : 0 < R)
    (hy : LipschitzOnWith K Y {x : Plane | sq x < R ^ 2})
    (hi : Integrable δ (disk R))
    (hd : ∀ᵐ x ∂disk R, 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂disk R, sq (speed Y x) ≤ (1 + δ x) * sq x)
    (cost : (∫ x, δ x ∂disk R) ≤ I)
    (segment : (∫ z, max (pair Y z - pair id z) 0 ∂(disk R).prod (disk R)) ≤
      16 * (disk R).real univ * R ^ 2 * I) :
    (∫ z, |pair Y z - pair id z| ∂(disk R).prod (disk R)) ≤
      34 * (disk R).real univ * R ^ 2 * I := by
  have h := pair_scaled (shifted_area hy hi hd hv)
    (disk_moments LipschitzWith.id.lipschitzOnWith) (disk_moments (shift_lip hy))
    (centered_id R) (shift_centered hR hy) cost
  rw [shift_pair] at h
  exact h segment

/-- A square enclosure suffices for a uniform bound, avoiding polar coordinates. -/
theorem disk_mass_le (hR : 0 < R) : (disk R).real univ ≤ 4 * R ^ 2 := by
  let S := Icc (-R) R ×ˢ Icc (-R) R
  have cs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hi : Integrable (S.indicator (fun _ => (1:ℝ))) := by
    rw [integrable_indicator_iff cs.measurableSet]
    exact ContinuousOn.integrableOn_compact cs continuous_const.continuousOn
  rw [disk_mass]
  refine (integral_mono ((weight_cont R).integrable_of_hasCompactSupport (weight_compact R)) hi ?_).trans ?_
  · intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact weight_le R x
    · rw [indicator_of_notMem hx]
      suffices R ^ 2 ≤ sq x by rw [weight_zero this]
      by_contra! h
      apply hx
      unfold sq at h
      have f := sq_le_sq.mp (by linarith [sq_nonneg x.2] : x.1 ^ 2 ≤ R ^ 2)
      have g := sq_le_sq.mp (by linarith [sq_nonneg x.1] : x.2 ^ 2 ≤ R ^ 2)
      rw [abs_of_pos hR] at f g
      exact ⟨abs_le.mp f, abs_le.mp g⟩
  · rw [integral_indicator cs.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    have vol : (volume : Measure Plane).real S =
        volume.real (Icc (-R) R) * volume.real (Icc (-R) R) := by
      change ((volume : Measure ℝ).prod volume).real (Icc (-R) R ×ˢ Icc (-R) R) = _
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      rfl
    rw [vol, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ R - -R)]
    exact le_of_eq (by ring)

end Thomson.DyadicGeo.DiskMoment.Green

