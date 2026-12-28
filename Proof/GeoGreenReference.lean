module

public import GeoGreenHalf
public import GeoGreenTransfer

@[expose] public section

/-!
# Comparing the developed disk with orthogonal projection

Under gnomonic coordinates, the projection of a point onto the fixed tangent plane
is x / √(1+|x|²). This file tracks the error from replacing x by that projection and
transports the resulting pair bound to a possibly smaller source measure.
-/

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment.Green
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Real

def reference (x : Plane) : Plane := (√(1 + sq x))⁻¹ • x

variable {ℓ : ℝ}

private theorem sq_nn (x : Plane) : 0 ≤ sq x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem continuous_reference : Continuous reference := by
  have hp (x : Plane) : 0 < √(1 + sq x) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nn x))
  exact ((continuous_const.add cont_sq).sqrt.inv₀ fun x => (hp x).ne').smul continuous_id

theorem reference_factor (x : Plane) :
    |(√(1 + sq x))⁻¹| ≤ 1 ∧ |(√(1 + sq x))⁻¹ - 1| ≤ sq x / 2 := by
  have h : 1 ≤ √(1 + sq x) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nn x))
  have hp := zero_lt_one.trans_le h
  have hz := inv_le_one_of_one_le₀ h
  rw [abs_of_pos (inv_pos.mpr hp), abs_of_nonpos (sub_nonpos.mpr hz)]
  refine ⟨hz, ?_⟩
  have u : 1 - (√(1 + sq x))⁻¹ ≤ √(1 + sq x) - 1 := by
    field_simp
    linarith only [sq_nonneg (√(1 + sq x)-1)]
  have e := Real.sq_sqrt (add_nonneg zero_le_one (sq_nn x))
  linarith only [u,e,sq_nonneg (√(1 + sq x)-1)]

private theorem coordinate (hl : 0 < ℓ) {x : Plane} (hx : x ∈ interior ℓ)
    {u : ℝ} (hu : u^2 ≤ sq x) :
    |u| ≤ ℓ ∧ |(√(1 + sq x))⁻¹ * u| ≤ ℓ ∧
    |(√(1 + sq x))⁻¹ * u - u| ≤ ℓ^3 / 2 := by
  change sq x < ℓ^2 at hx
  have a := sq_le_sq.mp (hu.trans hx.le)
  rw [abs_of_pos hl] at a
  obtain ⟨b,c⟩ := reference_factor x
  refine ⟨a,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) b).trans a
  · rw [← sub_one_mul, abs_mul]
    have d : |(√(1 + sq x))⁻¹ - 1| ≤ ℓ^2 / 2 := by linarith only [c,hx]
    exact (mul_le_mul d a (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem coord_change (hl : 0 < ℓ) {u v a b : ℝ}
    (hu : |u| ≤ ℓ ∧ |a| ≤ ℓ ∧ |a-u| ≤ ℓ^3/2)
    (hv : |v| ≤ ℓ ∧ |b| ≤ ℓ ∧ |b-v| ≤ ℓ^3/2) :
    |(u-v)^2 - (a-b)^2| ≤ 4 * ℓ^4 := by
  have sub : |(u-v)-(a-b)| ≤ ℓ^3 := by
    rw [show u-v-(a-b) = (b-v)-(a-u) by ring]
    linarith only [abs_sub (b-v) (a-u),hu.2.2,hv.2.2]
  have add : |(u-v)+(a-b)| ≤ 4*ℓ := by
    linarith only [abs_add_le (u-v) (a-b),abs_sub u v,abs_sub a b,hu.1,hv.1,hu.2.1,hv.2.1]
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul add sub (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem reference_pair (hl : 0 < ℓ) {z : Plane × Plane}
    (hx : z.1 ∈ interior ℓ) (hy : z.2 ∈ interior ℓ) :
    |pair id z - pair reference z| ≤ 8 * ℓ^4 := by
  have fst (x : Plane) := (show x.1 ^ 2 ≤ sq x from le_add_of_nonneg_right (sq_nonneg _))
  have snd (x : Plane) := (show x.2 ^ 2 ≤ sq x from le_add_of_nonneg_left (sq_nonneg _))
  have a := coord_change hl (coordinate hl hx (fst _)) (coordinate hl hy (fst _))
  have b := coord_change hl (coordinate hl hx (snd _)) (coordinate hl hy (snd _))
  simp only [pair, id_eq, sq, reference, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at a b ⊢
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

private theorem box_subset (hl : 0 < ℓ) :
    interior ℓ ⊆ Icc (-ℓ) ℓ ×ˢ Icc (-ℓ) ℓ := by
  intro x hx
  have f := sq_le_sq.mp ((le_add_of_nonneg_right (sq_nonneg x.2) :
    x.1^2 ≤ sq x).trans (show sq x < ℓ^2 from hx).le)
  have g := sq_le_sq.mp ((le_add_of_nonneg_left (sq_nonneg x.1) :
    x.2^2 ≤ sq x).trans (show sq x < ℓ^2 from hx).le)
  rw [abs_of_pos hl] at f g
  exact ⟨abs_le.mp f, abs_le.mp g⟩

theorem interior_finite (hl : 0 < ℓ) : IsFiniteMeasure (volume.restrict (interior ℓ)) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (box_subset hl)).trans_lt
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

theorem interior_mass (hl : 0 < ℓ) : volume.real (interior ℓ) ≤ 4 * ℓ^2 := by
  refine (measureReal_mono (μ := volume) (box_subset hl)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).trans ?_
  change ((volume : Measure ℝ).prod volume).real (Icc (-ℓ) ℓ ×ˢ Icc (-ℓ) ℓ) ≤ _
  rw [measureReal_prod_prod, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ ℓ - -ℓ)]
  exact le_of_eq (by ring)

section Transport
variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
  {Y Z X : α → Plane} {A B J : ℝ}

theorem transport_moments (hm : μ ≤ ENNReal.ofReal J • ν)
    (h : Moments ν (fun _ => 1) Y) : Moments μ (fun _ => 1) Y :=
  ⟨(h.mass.smul_measure ENNReal.ofReal_ne_top).mono_measure hm,
    (h.x.smul_measure ENNReal.ofReal_ne_top).mono_measure hm,
    (h.y.smul_measure ENNReal.ofReal_ne_top).mono_measure hm,
    (h.second.smul_measure ENNReal.ofReal_ne_top).mono_measure hm⟩

theorem PairCost.trans (h : PairCost μ Y X A) (k : PairCost μ X Z B) :
    PairCost μ Y Z (A+B) := by
  have i : Integrable (fun z => pair Y z - pair Z z) (μ.prod μ) := by
    exact (h.int.add k.int).congr (ae_of_all _ fun _ => sub_add_sub_cancel _ _ _)
  refine ⟨i, ?_⟩
  have t := integral_mono i.abs (h.int.abs.add k.int.abs)
    (fun z => abs_sub_le (pair Y z) (pair X z) (pair Z z))
  rw [integral_add' h.int.abs k.int.abs] at t
  exact t.trans (add_le_add h.bound k.bound)

theorem PairCost.weaken (h : PairCost μ Y Z A) (he : A ≤ B) : PairCost μ Y Z B :=
  ⟨h.int, h.bound.trans he⟩

theorem PairCost.transport [SFinite μ] [SFinite ν] (h : PairCost ν Y Z B)
    (hm : μ ≤ ENNReal.ofReal J • ν) (hj : 0 ≤ J) : PairCost μ Y Z (J^2 * B) := by
  have d := Measure.prod_mono hm hm
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul hj,
    ← pow_two] at d
  have i := h.int.smul_measure (ENNReal.ofReal_ne_top (r := J^2))
  refine ⟨i.mono_measure d, ?_⟩
  refine (integral_mono_measure d (ae_of_all _ fun _ => abs_nonneg _) i.abs).trans ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)
end Transport

variable {K : ℝ≥0} {Y : Plane → Plane}

theorem local_moments (hl : 0 < ℓ) (hy : LipschitzOnWith K Y (interior (2*ℓ))) :
    Moments (volume.restrict (interior ℓ)) (fun _ => 1) Y := by
  have h := half_le (show 0 < 2*ℓ by positivity)
  rw [mul_div_cancel_left₀ ℓ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact transport_moments h (disk_moments hy)

theorem cont_moments (hl : 0 < ℓ) (hy : Continuous Y) :
    Moments (volume.restrict (interior ℓ)) (fun _ => 1) Y := by
  have aux (f : Plane → ℝ) (hf : Continuous f) :
      Integrable (fun x => f (Y x)) (volume.restrict (interior ℓ)) :=
    ((hf.comp hy).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (box_subset hl)
  let := interior_finite hl
  refine ⟨integrable_const _, ?_, ?_, ?_⟩ <;> simp only [one_mul]
  · exact aux Prod.fst continuous_fst
  · exact aux Prod.snd continuous_snd
  · exact aux sq cont_sq

theorem reference_cost (hl : 0 < ℓ) :
    PairCost (volume.restrict (interior ℓ)) id reference (128 * ℓ^8) := by
  let ν := (volume : Measure Plane).restrict (interior ℓ)
  let : IsFiniteMeasure ν := interior_finite hl
  have hm : ∀ᵐ z ∂ν.prod ν, z.1 ∈ interior ℓ ∧ z.2 ∈ interior ℓ := by
    have h : ∀ᵐ x ∂ν, x ∈ interior ℓ := ae_restrict_mem (measurable_interior _)
    exact (Measure.quasiMeasurePreserving_fst.ae h).and
      (Measure.quasiMeasurePreserving_snd.ae h)
  have ia (X : Plane → Plane) (hx : Continuous X) : Integrable (pair X) (ν.prod ν) := by
    have m := cont_moments hl hx
    simpa only [one_mul] using (polarization m m).1
  have i := (ia id continuous_id).sub (ia reference continuous_reference)
  refine ⟨i, ?_⟩
  have t := integral_mono_ae i.abs (integrable_const (8 * ℓ^4))
    (hm.mono fun _ h => reference_pair hl h.1 h.2)
  rw [integral_const, smul_eq_mul, ← univ_prod_univ, measureReal_prod_prod,
    show ν.real univ = volume.real (interior ℓ) from measureReal_restrict_apply_univ _] at t
  refine t.trans ?_
  have p := mul_le_mul (interior_mass hl) (interior_mass hl) measureReal_nonneg (by positivity)
  exact (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ 8*ℓ^4)).trans_eq (by ring)

variable {δ : Plane → ℝ}

theorem reference_comparison (hl : 0 < ℓ) (hy : LipschitzOnWith K Y (interior (2*ℓ)))
    (hi : IntegrableOn δ (interior (2*ℓ)))
    (hn : 0 ≤ᵐ[volume.restrict (interior (2*ℓ))] δ)
    (hd : ∀ᵐ x ∂volume.restrict (interior (2*ℓ)), 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂volume.restrict (interior (2*ℓ)), ∀ v,
      sq (fderiv ℝ Y x v) ≤ (1 + δ x) * sq v) :
    PairCost (volume.restrict (interior ℓ)) Y reference
      (272 * π / 9 * (2*ℓ)^4 * (∫ x in interior (2*ℓ), δ x) + 128 * ℓ^8) := by
  obtain ⟨_,b⟩ := half_pair (by positivity : 0 < 2*ℓ) hy hi hn hd hv
  rw [mul_div_cancel_left₀ ℓ (by norm_num : (2:ℝ) ≠ 0)] at b
  let := interior_finite hl
  have m := local_moments hl hy
  have n := cont_moments hl (Y := id) continuous_id
  have i₁ := (polarization m m).1
  have i₂ := (polarization n n).1
  simp only [one_mul] at i₁ i₂
  exact PairCost.trans ⟨i₁.sub i₂,b⟩ (reference_cost hl)

variable {μ : Measure Plane} {J A E : ℝ}

/-- The error budget E can be the unweighted strain integral over the larger cap.
J measures domination of the spherical source in coordinates and A bounds the
integrated local differential error. Neither constant depends on the scale. -/
def referenceConstant (J A : ℝ) := J^2 * (4352 * π / 9 * A + 128)

theorem referenceConstant_nonneg (J : ℝ) (ha : 0 ≤ A) : 0 ≤ referenceConstant J A := by
  unfold referenceConstant
  positivity

theorem source_comparison [IsFiniteMeasure μ] (hl : 0 < ℓ) (he : 0 ≤ E) (hj : 0 ≤ J)
    (hm : μ ≤ ENNReal.ofReal J • volume.restrict (interior ℓ))
    (hy : LipschitzOnWith K Y (interior (2*ℓ)))
    (hi : IntegrableOn δ (interior (2*ℓ)))
    (hn : 0 ≤ᵐ[volume.restrict (interior (2*ℓ))] δ)
    (hd : ∀ᵐ x ∂volume.restrict (interior (2*ℓ)), 1 - δ x ≤ area Y x)
    (hv : ∀ᵐ x ∂volume.restrict (interior (2*ℓ)), ∀ v,
      sq (fderiv ℝ Y x v) ≤ (1 + δ x) * sq v)
    (cost : (∫ x in interior (2*ℓ), δ x) ≤ A * (E + ℓ^4)) :
    Moments μ (fun _ => 1) Y ∧ Moments μ (fun _ => 1) reference ∧
      PairCost μ Y reference (referenceConstant J A * (ℓ^4 * E + ℓ^8)) := by
  let _ := interior_finite hl
  refine ⟨transport_moments hm (local_moments hl hy),
    transport_moments hm (cont_moments hl continuous_reference), ?_⟩
  have h := (reference_comparison hl hy hi hn hd hv).transport hm hj
  apply h.weaken
  unfold referenceConstant
  rw [mul_assoc (J^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have t := mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 272 * π / 9 * (2*ℓ)^4)
  linarith only [t, show 0 ≤ ℓ^4 * E by positivity]

end Thomson.DyadicGeo.DiskMoment.Green

