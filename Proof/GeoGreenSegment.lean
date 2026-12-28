module

public import GeoGreenBlend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal

local instance : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

theorem convex_interior (R : ℝ) : Convex ℝ (interior R) := by
  intro x hx y hy a b ha hb hab
  have e : a = 1-b := by linarith
  rw [e]
  exact blend_mem hx hy ⟨hb, by linarith⟩

theorem blend_eq (t : ℝ) (x y : Plane) :
    blend t (x,y) = x + t • (y-x) := by
  simp only [blend, smul_sub, sub_smul, one_smul]
  abel

theorem blend_lipschitz (x y : Plane) :
    LipschitzWith ‖y-x‖₊ (fun t => blend t (x,y)) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  simp only [blend_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, coe_nnnorm]
  exact le_of_eq (mul_comm _ _)

theorem blend_deriv (x y : Plane) (t : ℝ) :
    HasDerivAt (fun s => blend s (x,y)) (y-x) t := by
  simp only [blend_eq]
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x

def projection (p : Plane) : Plane →L[ℝ] ℝ :=
  p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem proj_bound (p u : Plane) : 2 * projection p u ≤ sq p + sq u := by
  change 2 * (p.1 * u.1 + p.2 * u.2) ≤ _
  unfold sq
  linarith only [sq_nonneg (p.1-u.1), sq_nonneg (p.2-u.2)]

theorem proj_end (p : Plane) : projection p p = sq p := by
  change p.1 * p.1 + p.2 * p.2 = _
  simp [sq, pow_two]

variable {R : ℝ} {K : ℝ≥0} {Y : Plane → Plane} {δ : Plane → ℝ}

theorem single_segment (hy : LipschitzOnWith K Y (interior R))
    {x y : Plane} (hx : x ∈ interior R) (hy' : y ∈ interior R)
    (hi : IntegrableOn (fun t => δ (blend t (x,y))) (Ioc (0:ℝ) 1))
    (ha : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1),
      DifferentiableAt ℝ Y (blend t (x,y)) ∧ 0 ≤ δ (blend t (x,y)) ∧
      ∀ v, sq (fderiv ℝ Y (blend t (x,y)) v) ≤ (1 + δ (blend t (x,y))) * sq v) :
    max (pair Y (x,y) - pair id (x,y)) 0 ≤
      4 * R^2 * ∫ t in Ioc (0:ℝ) 1, δ (blend t (x,y)) := by
  let P := Y y - Y x
  let f := projection P ∘ Y ∘ fun t => blend t (x,y)
  have maps : MapsTo (fun t => blend t (x,y)) (uIcc 0 1) (interior R) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht => blend_mem hx hy' ht
  have hf : AbsolutelyContinuousOnInterval f 0 1 :=
    (projection P).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hy.comp_absolutelyContinuousOnInterval maps
        (blend_lipschitz x y).lipschitzOnWith.absolutelyContinuousOnInterval)
  have ef : (∫ t in Ioc (0:ℝ) 1, deriv f t) = sq P := by
    rw [← intervalIntegral.integral_of_le zero_le_one, hf.integral_deriv_eq_sub]
    simp only [f, Function.comp_apply, blend, sub_self, sub_zero, one_smul, zero_smul,
      zero_add, add_zero, ← map_sub]
    exact proj_end P
  have v : sq (y-x) ≤ 4 * R^2 := by
    change sq x < R^2 at hx
    change sq y < R^2 at hy'
    linarith only [sq_sub_le y x,hx,hy']
  have hb : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), 2 * deriv f t ≤
      (sq P + sq (y-x)) + 4 * R^2 * δ (blend t (x,y)) := by
    filter_upwards [ha] with t ht
    have d : deriv f t = projection P (fderiv ℝ Y (blend t (x,y)) (y-x)) :=
      ((projection P).hasFDerivAt.comp_hasDerivAt t
        (ht.1.hasFDerivAt.comp_hasDerivAt t (blend_deriv x y t))).deriv
    rw [d]
    apply (proj_bound _ _).trans
    linarith only [ht.2.2 (y-x), mul_le_mul_of_nonneg_right v ht.2.1]
  have if' : IntegrableOn (deriv f) (Ioc (0:ℝ) 1) :=
    hf.intervalIntegrable_deriv.1
  have hk : IntegrableOn (fun _ => sq P + sq (y-x)) (Ioc (0:ℝ) 1) := integrable_const _
  have h := integral_mono_ae (if'.integrable.const_mul 2)
    (hk.integrable.add (hi.integrable.const_mul (4*R^2))) hb
  rw [integral_add' hk.integrable (hi.integrable.const_mul (4*R^2)), integral_const_mul,
    integral_const_mul, ef, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul] at h
  norm_num at h
  have inv (a b : Plane) : sq (a-b) = sq (b-a) := by
    simp only [sq, Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [pair, id_eq]
  apply max_le
  · rw [inv (Y x) (Y y), inv x y]
    change sq P - _ ≤ _
    linarith only [h]
  · exact mul_nonneg (by positivity) (integral_nonneg_of_ae (ha.mono fun _ h => h.2.1))

theorem ae_differentiable (hy : LipschitzOnWith K Y (interior R)) :
    ∀ᵐ x ∂volume.restrict (interior R), DifferentiableAt ℝ Y x := by
  filter_upwards [hy.ae_differentiableWithinAt (μ := volume) (measurable_interior R),
      ae_restrict_mem (measurable_interior R)] with x hx h
  exact hx.differentiableAt ((isOpen_lt cont_sq continuous_const).mem_nhds h)

theorem pair_integrable (hy : LipschitzOnWith K Y (interior R)) :
    Integrable (pair Y) ((disk R).prod (disk R)) := by
  have m := disk_moments hy
  simpa only [one_mul] using (polarization m m).1

theorem positive_pair (hy : LipschitzOnWith K Y (interior R))
    (hi : IntegrableOn δ (interior R))
    (hn : 0 ≤ᵐ[volume.restrict (interior R)] δ)
    (hv : ∀ᵐ x ∂volume.restrict (interior R), ∀ v,
      sq (fderiv ℝ Y x v) ≤ (1 + δ x) * sq v) :
    (∫ z, max (pair Y z - pair id z) 0 ∂(disk R).prod (disk R)) ≤
      16 * (disk R).real univ * R ^ 2 * ∫ x in interior R, δ x := by
  obtain ⟨i,c⟩ := travel_cost hi hn
  have a := travel_ae ((ae_differentiable hy).and (hn.and hv))
  unfold pathLaw at i c a
  have j : Integrable (pair id) ((disk R).prod (disk R)) :=
    pair_integrable LipschitzWith.id.lipschitzOnWith
  refine (integral_mono_ae (((pair_integrable hy).sub j).pos_part)
    (i.integral_prod_left.const_mul (4 * R^2)) ?_).trans ?_
  · filter_upwards [ends_inside R, i.prod_right_ae, Measure.ae_ae_of_ae_prod a] with z hz it ht
    exact single_segment hy hz.1 hz.2 it ht
  · rw [integral_const_mul, ← integral_prod _ i]
    refine (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 4 * R^2)).trans ?_
    exact le_of_eq (by ring)

/-- Weighted two-point error bound, with no inputs concerning individual segments. -/
theorem full_pair (hR : 0 < R) (hy : LipschitzOnWith K Y (interior R))
    (hi : IntegrableOn δ (interior R))
    (hn : 0 ≤ᵐ[volume.restrict (interior R)] δ)
    (hd : ∀ᵐ x ∂volume.restrict (interior R), 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂volume.restrict (interior R), ∀ v,
      sq (fderiv ℝ Y x v) ≤ (1 + δ x) * sq v) :
    (∫ z, |pair Y z - pair id z| ∂(disk R).prod (disk R)) ≤
      34 * (disk R).real univ * R ^ 2 * ∫ x in interior R, δ x := by
  refine absolute_pair hR hy (hi.integrable.mono_measure (disk_le R))
    (hd.filter_mono (ae_mono (disk_le R))) ?_ (integral_mono_measure (disk_le R) hn hi)
    (positive_pair hy hi hn hv)
  filter_upwards [hv.filter_mono (ae_mono (disk_le R))] with x hx
  have h : sq (turn x) = sq x := by simp [turn, sq, add_comm]
  exact (hx (turn x)).trans_eq (congrArg ((1 + δ x) * ·) h)

theorem full_pair_uniform (hR : 0 < R) (hy : LipschitzOnWith K Y (interior R))
    (hi : IntegrableOn δ (interior R))
    (hn : 0 ≤ᵐ[volume.restrict (interior R)] δ)
    (hd : ∀ᵐ x ∂volume.restrict (interior R), 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂volume.restrict (interior R), ∀ v,
      sq (fderiv ℝ Y x v) ≤ (1 + δ x) * sq v) :
    (∫ z, |pair Y z - pair id z| ∂(disk R).prod (disk R)) ≤
      136 * R ^ 4 * ∫ x in interior R, δ x := by
  refine (full_pair hR hy hi hn hd hv).trans ?_
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg_of_ae hn)
  linarith only [mul_le_mul_of_nonneg_right (disk_mass_le hR) (sq_nonneg R)]

end Thomson.DyadicGeo.DiskMoment.Green

