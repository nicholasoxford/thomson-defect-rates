module

public import GoelLink
public import Arc

@[expose] public section

/-!
# Direct comparison with Goel's intrinsic distance

Goel's definition takes an infimum of extended variations over paths.
Every path pays at least the extrinsic distance. A constant-speed great
circle provides the opposite bound by the arc, even for antipodal points.
The argument uses the variation of the identity function on [0,1].
-/

noncomputable section
namespace Thomson.Trade
open Real Set SphericalCrystallization
open scoped ENNReal NNReal

theorem sc_lower {p q : Point} (_hp : ‖p‖ = 1) (_hq : ‖q‖ = 1) :
    ENNReal.ofReal (dist p q) ≤ SCdist p q := by
  unfold SCdist geodesicDist
  refine le_iInf fun γ => le_iInf fun path => ?_
  have bound := eVariationOn.edist_le γ
    (left_mem_Icc.mpr (zero_le_one' ℝ)) (right_mem_Icc.mpr (zero_le_one' ℝ))
  rwa [path.2.2.1, path.2.2.2, edist_dist] at bound

private theorem unit_perp {p : Point} (hp : ‖p‖ = 1) :
    ∃ v : Point, ‖v‖ = 1 ∧ inner ℝ p v = 0 := by
  let e : Point := EuclideanSpace.single 0 1
  let f : Point := EuclideanSpace.single 1 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have hf : ‖f‖ = 1 := by simp [f, EuclideanSpace.single]
  let E := (Submodule.span ℝ {e-p})ᗮ.reflection
  have heq : E e = p := Submodule.reflection_sub (he.trans hp.symm)
  refine ⟨E f, (E.norm_map _).trans hf, ?_⟩
  rw [← heq, E.inner_map_map]
  simp [e,f,EuclideanSpace.inner_single_left]

/-- The plane containing the two points is represented by a unit tangent
at the first point. When the projection vanishes any such tangent works. -/
private theorem arc_frame {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ v : Point, ‖v‖ = 1 ∧ inner ℝ p v = 0 ∧
      cos (arc p q) • p + sin (arc p q) • v = q := by
  have d : dist p q ≤ 2 := by linarith only [dist_le_norm_add_norm p q,hp,hq]
  have angle : inner ℝ p q = cos (arc p q) := by
    have e : dist p q ^ 2 = 1^2 - 2 * inner ℝ p q + 1^2 := by
      rw [dist_eq_norm,norm_sub_sq_real,hp,hq]
    rw [arc, cos_two_mul_eq_one_sub, sin_arcsin (by linarith [dist_nonneg (x:=p) (y:=q)])
      (by linarith only [d])]
    linarith only [e]
  let a := arc p q
  let w := q - cos a • p
  have perp : inner ℝ p w = 0 := by
    rw [show w = _ from rfl, inner_sub_right, real_inner_smul_right, angle,
      real_inner_self_eq_norm_sq,hp]
    simp [a]
  have norm : ‖w‖^2 = sin a ^ 2 := by
    rw [show w = _ from rfl,norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm p q,angle, norm_smul,Real.norm_eq_abs,hp,hq,mul_one,sq_abs]
    change 1^2 - 2 * (cos a * cos a) + cos a ^ 2 = _
    linarith only [cos_sq_add_sin_sq a]
  have last : cos a • p + w = q := add_sub_cancel _ _
  by_cases zero : sin a = 0
  · obtain ⟨v,hv,orth⟩ := unit_perp hp
    have eq : w = 0 := norm_eq_zero.mp (by rw [zero] at norm; nlinarith)
    refine ⟨v,hv,orth,?_⟩
    change cos a • p + sin a • v = _
    rwa [zero, zero_smul, ← eq]
  · refine ⟨(sin a)⁻¹ • w, ?_, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, inv_pow, norm, inv_mul_cancel₀ (pow_ne_zero _ zero), one_pow]
    · rw [real_inner_smul_right,perp,mul_zero]
    · rw [smul_inv_smul₀ zero]
      exact last

private def sweep (p v : Point) (a t : ℝ) := cos (a*t) • p + sin (a*t) • v

private theorem sweep_inner {p v : Point} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (perp : inner ℝ p v = 0) (a s t : ℝ) :
    inner ℝ (sweep p v a s) (sweep p v a t) = cos (a*(s-t)) := by
  have vp := (real_inner_comm p v).trans perp
  simp only [sweep, inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hp,hv,perp,vp,mul_sub,cos_sub]
  ring

private theorem sweep_norm {p v : Point} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (perp : inner ℝ p v = 0) (a t : ℝ) :
    ‖sweep p v a t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,
    sweep_inner hp hv perp,sub_self,mul_zero,cos_zero,one_pow]

private theorem sweep_lipschitz {p v : Point} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (perp : inner ℝ p v = 0) {a : ℝ} (ha : 0 ≤ a) :
    LipschitzWith (⟨a,ha⟩ : ℝ≥0) (sweep p v a) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist _ _ ≤ a * dist s t
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg ha dist_nonneg), dist_eq_norm,
    norm_sub_sq_real, sweep_norm hp hv perp, sweep_norm hp hv perp,
    sweep_inner hp hv perp, Real.dist_eq, mul_pow, sq_abs, ← mul_pow]
  linarith only [one_sub_sq_div_two_le_cos (x := a*(s-t))]

theorem sc_upper_all {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    SCdist p q ≤ ENNReal.ofReal (arc p q) := by
  obtain ⟨v,hv,perp,arrive⟩ := arc_frame hp hq
  let γ := sweep p v (arc p q)
  have ha : 0 ≤ arc p q := dist_nonneg.trans (arc_bounds hp hq).1
  have lip : LipschitzWith (⟨arc p q,ha⟩ : ℝ≥0) γ := sweep_lipschitz hp hv perp ha
  have path : IsPathIn (unitSphere 2) p q γ := by
    refine ⟨lip.continuous.continuousOn, fun t _ => ?_, ?_, ?_⟩
    · simpa [unitSphere, Metric.mem_sphere] using sweep_norm hp hv perp (arc p q) t
    · simp [γ,sweep]
    · simpa [γ,sweep] using arrive
  unfold SCdist geodesicDist
  refine iInf_le_of_le γ (iInf_le_of_le path ?_)
  have bound := lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (Icc (0:ℝ) 1))
  rw [Function.comp_id,eVariationOn_id_Icc,sub_zero,ENNReal.ofReal_one,mul_one] at bound
  rw [ENNReal.ofReal_eq_coe_nnreal ha]
  exact bound

theorem sc_upper {p q : Point} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (_small : dist p q ≤ 1/2) : SCdist p q ≤ ENNReal.ofReal (arc p q) :=
  sc_upper_all hp hq

end Thomson.Trade
