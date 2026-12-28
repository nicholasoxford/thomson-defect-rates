module

public import GeoCapMetric
public import GeoLineLip
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

/-!
# Lipschitz regularity through the actual sector interfaces

Each closed sector admits a Lipschitz expression. Around a point, every
sector encountered sufficiently nearby also contains the point. Thus a
single constant works for all pairs consisting of the point and a close
neighbor. Continuous induction along the source segment gives the full
Lipschitz bound for any Lipschitz parametrization from a convex domain.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Set Filter Topology FineStar FineStar.Cycle
open scoped NNReal

theorem SixthMotion.preserve_dist (M : SixthMotion) (u v : ℂ) :
    dist (M.act u) (M.act v) = dist u v := by
  rw [act,act,dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul,
    Complex.norm_eq_one_of_pow_eq_one M.sixth (by decide),one_mul]

variable {n : ℕ} {x : Config n} {i : Fin n} {t : ℝ}
  {y : Fin 6 → Fin n} {φ : Fin 6 → ℝ}

private theorem face_compact (L : FaceCoordinates) : IsCompact (faceCone L) := by
  refine (isCompact_sphere (0:Point) 1).of_isClosed_subset (faceCone_closed L) ?_
  intro p hp
  rw [Metric.mem_sphere,dist_zero_right]
  exact hp.1

private theorem face_lipschitz (L : FaceCoordinates) (U V : ℂ)
    (good : ∀ p ∈ faceCone L, 0 < faceDenom L p) :
    ∃ K, LipschitzOnWith K (faceMap L U V) (faceCone L) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (face_compact L)
  intro p hp
  have h : ContDiffAt ℝ 1 (faceMap L U V) p := faceMap_regular (good p hp) U V 1
  obtain ⟨K,A,hA,lip⟩ := h.exists_lipschitzOnWith
  exact ⟨K,A,mem_nhdsWithin_of_mem_nhds hA,lip⟩

theorem chart_radial_lip (c : Cycle x t i y φ) (unit : ∀ l, ‖x l‖ = 1)
    (tol : t ≤ 1/100000) (small : spacing n ≤ 1/100) :
    ∃ K : ℝ≥0, ∀ p ∈ starBall x i, ∀ᶠ q in 𝓝[starBall x i] p,
      dist (chart x i y p) (chart x i y q) ≤ K * dist p q := by
  obtain ⟨L,cover,form⟩ := c.chart_formula unit tol small
  let F (a : Fin 6) := faceMap (L a) (label x i y (y a)) (label x i y (y (a+1)))
  have eq (a) (p) (hp : p ∈ faceCone (L a)) : chart x i y p = F a p := by
    rw [(form a p hp).2]
    simp only [F,faceMap,faceWeight,liftScale,smul_add,smul_smul]
  choose K lip using fun a => face_lipschitz (L a) (label x i y (y a))
    (label x i y (y (a+1))) (fun p hp => (form a p hp).1)
  refine ⟨Finset.univ.sup K,?_⟩
  intro p _
  have same : ∀ᶠ q in 𝓝 p, ∀ a, q ∈ faceCone (L a) → p ∈ faceCone (L a) := by
    apply eventually_all.mpr
    intro a
    by_cases hp : p ∈ faceCone (L a)
    · exact Eventually.of_forall fun _ _ => hp
    filter_upwards [(faceCone_closed (L a)).isOpen_compl.mem_nhds hp] with q hq
    exact fun h => (hq h).elim
  filter_upwards [self_mem_nhdsWithin,same.filter_mono nhdsWithin_le_nhds] with q hq h
  obtain ⟨a,ha⟩ := mem_iUnion.mp (cover hq)
  rw [eq a p (h a ha),eq a q ha]
  exact ((lip a).weaken (Finset.le_sup (f := K) (Finset.mem_univ a))).dist_le_mul _ (h a ha) _ ha

variable {I : Type*} [Fintype I] {v : I → Fin n} {u : I → Fin 6 → Fin n}
    {ψ : I → Fin 6 → ℝ} {T : I → I → SixthMotion} {A : Set Point} {Y : A → ℂ}
    (h : Aligned x v u T A Y)
    (cycles : ∀ j, Cycle x t (v j) (u j) (ψ j))
    (unit : ∀ l, ‖x l‖ = 1) (tol : t ≤ 1/100000) (small : spacing n ≤ 1/100)
    (cover : ∀ p ∈ A, ∃ j, p ∈ starBall x (v j))

include h cycles unit tol small cover in
theorem Aligned.radial_lip :
    ∃ K : ℝ≥0, ∀ p ∈ A, ∀ᶠ q in 𝓝[A] p,
      dist (capExtension Y p) (capExtension Y q) ≤ K * dist p q := by
  choose K bound using fun j => chart_radial_lip (cycles j) unit tol small
  refine ⟨Finset.univ.sup K,?_⟩
  obtain ⟨M,loc,_,agree⟩ := h
  intro p hp
  let a : A := ⟨p,hp⟩
  obtain ⟨j,hj⟩ := cover p hp
  have op : IsOpen {q : A | dist (x (v j)) q.val < 7/10*spacing n} :=
    isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const
  have near : ∀ᶠ q : A in 𝓝 a, q.val ∈ starBall x (v j) := by
    filter_upwards [op.mem_nhds (x := a) hj.2] with q hq
    obtain ⟨_,hu⟩ := cover q.val q.property
    exact ⟨hu.1,hq⟩
  have sub : Tendsto (fun q : A => q.val) (𝓝 a) (𝓝[starBall x (v j)] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,near⟩
  rw [nhdsWithin_eq_map_subtype_coe hp,eventually_map]
  filter_upwards [near,loc a j hj,sub.eventually (bound j p hj)] with q hq eq b
  change dist (capExtension Y a.val) (capExtension Y q.val) ≤ _
  rw [capExtension_value Y a hj.1,capExtension_value Y q hq.1,
    agree a j hj,agree q j hq,eq,SixthMotion.preserve_dist]
  exact b.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := K) (Finset.mem_univ j))) dist_nonneg)

include h cycles unit tol small cover in
theorem Aligned.lipschitz_precomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (conv : Convex ℝ S) {f : E → Point} {L : ℝ≥0}
    (lip : LipschitzOnWith L f S) (into : MapsTo f S A) :
    ∃ K, LipschitzOnWith K (fun x => capExtension Y (f x)) S := by
  obtain ⟨K,bound⟩ := h.radial_lip cycles unit tol small cover
  have cont : ContinuousOn (capExtension Y) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : A.domRestrict (capExtension Y) = Y := by
      funext a
      obtain ⟨_,ha⟩ := cover a.val a.property
      exact capExtension_value Y a ha.1
    rw [eq]
    exact h.continuous cycles unit tol small cover
  refine ⟨K*L,lipschitz_of_radial_bound conv (cont.comp lip.continuousOn into) ?_⟩
  intro p hp
  have map : Tendsto f (𝓝[S] p) (𝓝[A] (f p)) :=
    (lip.continuousOn p hp).tendsto_nhdsWithin into
  filter_upwards [self_mem_nhdsWithin,map.eventually (bound _ (into hp))] with q hq b
  rw [NNReal.coe_mul,mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left (lip.dist_le_mul p hp q hq) K.2)

end Thomson.DyadicGeo
