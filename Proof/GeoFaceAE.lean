module

public import GeoFaceMetric
public import GeoLayer
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# Almost every point has an ambient face formula

There are only finitely many possible sector walls. Each is the zero
set of a nonzero linear coordinate, hence a null height level under the
round law. Off those walls all three weights of an active triangle are
strictly positive. On a whole ambient neighborhood the radial extension
of the star is given by the same smooth sector map.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Filter Topology Spherical RoundCenter FineStar FineStar.Cycle
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem linear_level_null (L : Point →ₗ[ℝ] ℝ) {q : Point} (one : L q = 1) :
    ∀ᵐ z : Center ∂RoundCenter.round, L z.val ≠ 0 := by
  let u := (InnerProductSpace.toDual ℝ Point).symm L.toContinuousLinearMap
  have repr (p : Point) : inner ℝ u p = L p := InnerProductSpace.toDual_symm_apply
  have pos : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro e
    have h := (repr q).trans one
    rw [e,inner_zero_left] at h
    exact zero_ne_one h
  let a : Center := ⟨‖u‖⁻¹ • u, by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']⟩
  filter_upwards [height_ae_ne a 0] with z nz
  intro bad
  apply nz
  change inner ℝ (‖u‖⁻¹ • u) z.val = 0
  rw [real_inner_smul_left,repr,bad,mul_zero]

variable {n : ℕ} {x : Config n} {p : Point} {i j k : Fin n}
    {t : ℝ} {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

theorem sector_walls_null (c : Cycle x t i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : t ≤ 1/1000) : ∀ᵐ z : Center ∂RoundCenter.round, ∀ a l,
      rayCoords (c.triple_independent unit tol a) l z.val ≠ 0 := by
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro l
  exact linear_level_null _ (q := ![x i,x (y a),x (y (a+1))] l)
    (Module.Basis.mk_coord_apply_eq l)

private theorem ray_from_cone
    (li : LinearIndependent ℝ ![x i,x j,x k])
    (ha : 0 < rayCoords li 0 p) (hb : 0 < rayCoords li 1 p)
    (hc : 0 < rayCoords li 2 p) : Nonempty (RayBary x p i j k) := by
  let L := rayCoords li
  have den : 0 < L 0 p + L 1 p + L 2 p := add_pos (add_pos ha hb) hc
  let r := (L 0 p + L 1 p + L 2 p)⁻¹
  have pos : 0 < r := inv_pos.mpr den
  have sum : r * L 0 p + r * L 1 p + r * L 2 p = 1 := by
    rw [← mul_add,← mul_add]
    exact inv_mul_cancel₀ den.ne'
  have eq : r • p = (r * L 0 p) • x i + (r * L 1 p) • x j + (r * L 2 p) • x k := by
    simpa only [smul_add,smul_smul] using congrArg (fun z => r • z) (rayCoords_repr li p)
  exact ⟨⟨r,_,_,_,pos,(mul_pos pos ha).le,(mul_pos pos hb).le,(mul_pos pos hc).le,sum,eq⟩⟩

def normalizeRay (p : Point) : Point := ‖p‖⁻¹ • p

theorem normalizeRay_unit (hp : 0 < ‖p‖) : ‖normalizeRay p‖ = 1 := by
  rw [normalizeRay,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']

theorem normalizeRay_self (hp : ‖p‖ = 1) : normalizeRay p = p := by
  rw [normalizeRay,hp,inv_one,one_smul]

theorem RayBary.normalize (r : RayBary x p i j k) (hp : 0 < ‖p‖) :
    ∃ s : RayBary x (normalizeRay p) i j k, ∀ f : Fin n → ℂ, s.eval f = r.eval f := by
  have eq : (r.scale * ‖p‖) • normalizeRay p = r.a • x i + r.b • x j + r.c • x k := by
    rw [normalizeRay,smul_smul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,r.ray]
  exact ⟨⟨_,_,_,_,mul_pos r.scale_pos hp,r.a_nonneg,r.b_nonneg,r.c_nonneg,r.total,eq⟩,
    fun _ => rfl⟩

theorem sector_neighborhood (c : Cycle x t i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : t ≤ 1/1000) (hp : ‖p‖ = 1) {a : Fin 6}
    (r : RayBary x p i (y a) (y (a+1))) (hr : 0 < r.a)
    (off : ∀ l, rayCoords (c.triple_independent unit tol a) l p ≠ 0) :
    (fun q => chart x i y (normalizeRay q)) =ᶠ[𝓝 p] sectorMap c unit tol a := by
  let li := c.triple_independent unit tol a
  let L := rayCoords li
  obtain ⟨_,scale,b,d⟩ := rayCoords_weights li r
  have eq : r.scale * faceDenom L p = 1 := by
    rw [← scale]
    exact inv_mul_cancel₀ (show faceDenom L p ≠ 0 from (rayCoords_weights li r).1.ne')
  rw [faceDenom] at eq
  have b' : r.scale * L 1 p = r.b := by rw [← scale]; exact b
  have d' : r.scale * L 2 p = r.c := by rw [← scale]; exact d
  have a' : 0 < r.scale * L 0 p := by linarith only [eq,b',d',hr,r.total]
  have pa := pos_of_mul_pos_right a' r.scale_pos.le
  have pb : 0 < L 1 p := lt_of_le_of_ne
    (nonneg_of_mul_nonneg_right (b'.symm ▸ r.b_nonneg) r.scale_pos) (off 1).symm
  have pc : 0 < L 2 p := lt_of_le_of_ne
    (nonneg_of_mul_nonneg_right (d'.symm ▸ r.c_nonneg) r.scale_pos) (off 2).symm
  have cont (l : Fin 3) : ContinuousAt (L l) p := (L l).continuous_of_finiteDimensional.continuousAt
  have nz : 0 < ‖p‖ := by rw [hp]; exact zero_lt_one
  filter_upwards [(cont 0).eventually (lt_mem_nhds pa),(cont 1).eventually (lt_mem_nhds pb),
    (cont 2).eventually (lt_mem_nhds pc),continuous_norm.continuousAt.eventually (lt_mem_nhds nz)]
    with q qa qb qc qn
  obtain ⟨w⟩ := ray_from_cone (x := x) (i := i) (j := y a) (k := y (a+1)) li qa qb qc
  obtain ⟨s,e⟩ := w.normalize qn
  rw [c.chart_eval unit tol s,e,← c.chart_eval unit tol w,(sector_at_ray c unit tol w).1]

end Thomson.DyadicGeo
