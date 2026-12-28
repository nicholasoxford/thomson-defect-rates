module

public import GeoWeightedKernel
public import GeoCapMetric

@[expose] public section

/-! # A single rigid motion survives all compatible averaging radii -/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Filter Topology Spherical RoundCenter SourceKernel FineStar
attribute [local instance] Spherical.sphMeas Spherical.sphBor

theorem SixthMotion.average_act (T : SixthMotion) {Y Z : Development}
    (hz : Integrable (fun q : Center => Z q.val) round)
    {r : ℝ} (hr : 0 < r) (rs : r ≤ 2) (p : Center)
    (eq : ∀ q : Center, dist p.val q.val ≤ r → Y q.val = T.act (Z q.val)) :
    average Y (bump r) p.val = T.act (average Z (bump r) p.val) := by
  let : CompactSpace Center := compact_sphere
  let K (q : Center) := bump r (p.val-q.val)
  have ck : Continuous K := (bump_smooth r).continuous.comp
    (continuous_const.sub continuous_subtype_val)
  have iz := hz.locallyIntegrable.integrable_smul_left_of_hasCompactSupport ck
    (HasCompactSupport.of_compactSpace _)
  have ik : Integrable K round := Spherical.integrable ck
  have h (q : Center) : K q • Y q.val = T.rot * (K q • Z q.val) + K q • T.offset := by
    by_cases hq : dist p.val q.val ≤ r
    · rw [eq q hq,SixthMotion.act,smul_add,mul_smul_comm]
    have off : K q = 0 := (SourceKernel.support hr 0 0 (lt_of_not_ge hq)).1
    simp [off]
  have mass : (∫ q, K q ∂round) = 1 := bump_mass hr rs p
  change (∫ q : Center, K q • Y q.val ∂round) = _
  simp_rw [h]
  rw [integral_add (iz.const_mul T.rot) (ik.smul_const T.offset),
    integral_const_mul,integral_smul_const,mass,one_smul]
  rfl

theorem SixthMotion.smooth_act (T : SixthMotion) {Y Z : Development}
    (hz : Integrable (fun q : Center => Z q.val) round)
    {r R : ℝ} (hr : 0 < r) (rs : r ≤ 2) (lt : r < R) (p : Center)
    (eq : ∀ q : Center, dist p.val q.val ≤ R → Y q.val = T.act (Z q.val)) :
    smoothed Y r =ᶠ[𝓝 p.val] fun x => T.act (smoothed Z r x) := by
  have pos : 0 < ‖p.val‖ := by rw [p.property]; exact zero_lt_one
  have close : ∀ᶠ x in 𝓝 p.val, dist p.val (normalizeRay x) < R-r := by
    have cn : ContinuousAt (fun x => dist p.val (normalizeRay x)) p.val :=
      continuousAt_const.dist (normal_smooth pos).continuousAt
    exact cn.eventually (gt_mem_nhds (by
      change dist p.val (normalizeRay p.val) < R-r
      rw [normalizeRay_self p.property,dist_self]
      exact sub_pos.mpr lt))
  filter_upwards [close,continuous_norm.continuousAt.eventually (lt_mem_nhds pos)] with x hx hn
  apply T.average_act hz hr rs ⟨_,normalizeRay_unit hn⟩
  intro q hq
  apply eq
  exact (dist_triangle _ (normalizeRay x) _).trans
    ((add_le_add hx.le hq).trans_eq (sub_add_cancel _ _))



theorem Aligned.same_motion {n : ℕ} {I : Type*} {x : Config n}
    {v : I → Fin n} {y : I → Fin 6 → Fin n} {D : I → I → SixthMotion}
    {o u : Point} {a b : ℝ} {Y : chordCap o a → ℂ} {Z : chordCap u b → ℂ}
    (hY : Aligned x v y D (chordCap o a) Y) (hZ : Aligned x v y D (chordCap u b) Z)
    (ho : ‖o‖ = 1) (hu : ‖u‖ = 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (cover : ∀ p ∈ chordCap o a, ∃ i, p ∈ starBall x (v i))
    (hz : Integrable (fun q : Center => capExtension Z q.val) round) :
    ∃ T : SixthMotion, ∀ (p : Center) {r R : ℝ}, 0 < r → r ≤ 2 → r < R →
    dist o p.val + R ≤ a → dist u p.val + R ≤ b →
    smoothed (capExtension Y) r =ᶠ[𝓝 p.val] fun x => T.act (smoothed (capExtension Z) r x) := by
  obtain ⟨T,t⟩ := hY.disk_transition hZ ho hu ha ha' hb hb' cover
  refine ⟨T,?_⟩
  intro p r R hr rs lt inside inside'
  apply T.smooth_act hz hr rs lt
  intro q hq
  have m : q.val ∈ chordCap o a :=
    ⟨q.property,(dist_triangle _ p.val _).trans ((add_le_add le_rfl hq).trans inside)⟩
  have m' : q.val ∈ chordCap u b :=
    ⟨q.property,(dist_triangle _ p.val _).trans ((add_le_add le_rfl hq).trans inside')⟩
  exact (capExtension_value Y ⟨q.val,m⟩ q.property).trans
    ((t _ m m').trans (congrArg T.act (capExtension_value Z ⟨q.val,m'⟩ q.property).symm))

end Thomson.DyadicGeo

