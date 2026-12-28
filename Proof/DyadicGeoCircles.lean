module

public import DyadicGeoShell

@[expose] public section

/-!
# Counting round circles which meet a compact region
A one-sided annulus gives a continuous approximation to the singular
circle kernel. Only its mass and symmetry are needed. Intersecting
nested compact thickenings gives an exact estimate for circles.
-/
noncomputable section
namespace Thomson.DyadicGeo
open MeasureTheory Real Set RoundCenter Spherical RadialStars Trade StrainCounts
open Filter Topology
attribute [local instance] Spherical.sphMeas Spherical.sphBor

variable {P : Set Center} {a b : ℝ}

def meets (P : Set Center) (a b : ℝ) : Set Center :=
  {z | ∃ x ∈ P, inner ℝ z.val x.val ∈ Icc a b}

theorem meets_compact (hp : IsCompact P) (a b : ℝ) : IsCompact (meets P a b) := by
  let : CompactSpace Center := Spherical.compact_sphere
  let f (q : Center × Center) := inner ℝ q.1.val q.2.val
  have cf : Continuous f := (continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)
  have eq : meets P a b =
      Prod.fst '' (((univ : Set Center) ×ˢ P) ∩ (f ⁻¹' Icc a b)) := by
    ext z
    constructor
    · rintro ⟨x,hx,hit⟩
      exact ⟨(z,x),⟨⟨mem_univ _,hx⟩,hit⟩,rfl⟩
    · rintro ⟨⟨y,x⟩,⟨⟨_,hx⟩,hit⟩,rfl⟩
      exact ⟨x,hx,hit⟩
  rw [eq]
  exact ((isCompact_univ.prod hp).inter_right (isClosed_Icc.preimage cf)).image continuous_fst

private def hit (P : Set Center) := P.indicator (fun _ => (1:ℝ))

private theorem hit_int (hp : IsCompact P) : Integrable (hit P) round :=
  (integrable_const _).indicator hp.measurableSet

private theorem avg_hit (hp : IsCompact P) (α : ℝ) :
    (∫ z, CapLip.average α (hit P) z ∂round) = round.real P * ((1-cos α)/2) := by
  have p := CapLip.pairing α (hit_int hp) (integrable_const (1:ℝ))
  have e (z : Center) : CapLip.average α (fun _ => (1:ℝ)) z = (1-cos α)/2 := by
    rw [CapLip.average,setIntegral_const,CapLip.cap_mass,smul_eq_mul,mul_one]
  simp_rw [mul_one,e] at p
  rw [p,integral_mul_const,hit,integral_indicator_const _ hp.measurableSet,smul_eq_mul,mul_one]

theorem meets_band (hp : IsCompact P) (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    round.real P ≤ round.real (meets P a b) := by
  have ca := cos_arccos ha (hab.le.trans hb)
  have cb := cos_arccos (ha.trans hab.le) hb
  let mass := (b-a)/2
  have mp : 0 < mass := by unfold mass; linarith
  have hm := (meets_compact hp a b).measurableSet
  have edge (z : Center) :
      CapLip.average (arccos a) (hit P) z - CapLip.average (arccos b) (hit P) z ≤
        (meets P a b).indicator (fun _ => mass) z := by
    let U := CapLip.cap (arccos a) z
    let V := CapLip.cap (arccos b) z
    have sub : V ⊆ U := by
      intro p hv
      change cos (arccos b) ≤ inner ℝ z.val p.val at hv
      change cos (arccos a) ≤ inner ℝ z.val p.val
      linarith only [ca,cb,hv,hab]
    have vm : MeasurableSet V := CapLip.cap_measurable _ _
    rw [CapLip.average,CapLip.average, ← setIntegral_sdiff vm (hit_int hp).integrableOn sub]
    by_cases hi : z ∈ meets P a b
    · rw [indicator_of_mem hi]
      have val : (∫ _ in U \ V, (1:ℝ) ∂round) = mass := by
        rw [setIntegral_sdiff vm integrableOn_const sub,setIntegral_const,setIntegral_const,
          smul_eq_mul,smul_eq_mul]
        unfold U V mass
        rw [CapLip.cap_mass,CapLip.cap_mass,ca,cb]
        ring
      apply le_trans _ val.le
      apply integral_mono (hit_int hp).integrableOn (integrable_const _)
      intro p
      by_cases inside : p ∈ P
      · exact (indicator_of_mem inside _).le
      · simp [hit,inside]
    · rw [indicator_of_notMem hi]
      apply le_of_eq
      apply setIntegral_eq_zero_of_forall_eq_zero
      rintro p ⟨hu,hv⟩
      apply indicator_of_notMem
      intro pp
      apply hi
      refine ⟨p,pp,?_⟩
      change cos (arccos a) ≤ inner ℝ z.val p.val at hu
      change ¬ cos (arccos b) ≤ inner ℝ z.val p.val at hv
      exact ⟨ca ▸ hu,by linarith only [cb,hv]⟩
  have bound := integral_mono ((CapLip.average_integrable _ (hit_int hp)).sub
    (CapLip.average_integrable _ (hit_int hp))) ((integrable_const mass).indicator hm) edge
  simp only [Pi.sub_apply] at bound
  rw [integral_sub (CapLip.average_integrable _ (hit_int hp))
    (CapLip.average_integrable _ (hit_int hp)),avg_hit hp,avg_hit hp,
    integral_indicator_const _ hm,smul_eq_mul,ca,cb] at bound
  apply (mul_le_mul_iff_left₀ mp).mp
  unfold mass at *
  linarith only [bound]


/-- The probability that the circle centered at z with height a meets P
is at least the probability area of P, with no regularity of its boundary. -/
theorem meets_circle (hp : IsCompact P) (ha : -1 ≤ a) (ha' : a < 1) :
    round.real P ≤ round.real (meets P a a) := by
  let b (n : ℕ) := a + (1-a)*(1/((n:ℝ)+1))
  have pos (n) : a < b n := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ha') (by positivity))
  have anti : Antitone b := by
    intro i j h
    unfold b
    gcongr
  have top (n) : b n ≤ 1 := (anti (Nat.zero_le n)).trans (by simp [b])
  have cv : Tendsto b atTop (𝓝 a) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1-a)).const_add a
  let F (n : ℕ) := meets P a (b n)
  have dec : Antitone F := by
    intro i j h z mem
    obtain ⟨x,hx,l,u⟩ := mem
    exact ⟨x,hx,l,u.trans (anti h)⟩
  have lim := tendsto_measure_iInter_atTop (μ := round)
    (fun n => (meets_compact hp a (b n)).measurableSet.nullMeasurableSet)
    dec ⟨0,measure_ne_top _ _⟩
  have bound : round.real P ≤ round.real (⋂ n, F n) := by
    apply ge_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top round _ ) |>.comp lim)
    exact Eventually.of_forall fun n => meets_band hp ha (top n) (pos n)
  apply bound.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  let T (n : ℕ) := P ∩ (height z ⁻¹' Icc a (b n))
  have cp (n) : IsCompact (T n) :=
    hp.inter_right (isClosed_Icc.preimage (height_cont z))
  have decr (n) : T (n+1) ⊆ T n :=
    fun _ e => ⟨e.1,e.2.1,e.2.2.trans (anti (Nat.le_succ n))⟩
  have ne (n) : (T n).Nonempty := by
    obtain ⟨x,hx,t⟩ := mem_iInter.mp hz n
    exact ⟨x,hx,t⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T decr ne (cp 0) (fun k => (cp k).isClosed)
  have hh := mem_iInter.mp hx
  exact ⟨x,(hh 0).1,(hh 0).2.1,ge_of_tendsto cv
    (Eventually.of_forall (fun n => (hh n).2.2))⟩

variable {ι : Type} {s : Finset ι} {p : ι → Center} {w α : ℝ}

/-- The centers selected by both tests in the circle argument. -/
def clean (P : Set Center) (s : Finset ι) (p : ι → Center) (α w : ℝ) :=
  meets P (cos α) (cos α) ∩ safe s p α w

theorem clean_meas (hp : IsCompact P) :
    MeasurableSet (clean P s p α w) :=
  (meets_compact hp _ _).measurableSet.inter safe_meas

theorem clean_mass (hp : IsCompact P) (area : 3/4 ≤ round.real P)
    (ha : 0 < α) (hs : α ≤ 1/10) (hw : 0 ≤ w)
    (small : (s.card:ℝ) * (2*α*w) ≤ 1/4) :
    1/2 ≤ round.real (clean P s p α w) := by
  have gap : cos α < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (show α ≤ π by linarith only [hs,pi_gt_three]) ha
  let E := meets P (cos α) (cos α)
  have live : 3/4 ≤ round.real E := area.trans (meets_circle hp (neg_one_le_cos _) gap)
  let bad := ⋃ i ∈ s, window α w (p i)
  have mb : MeasurableSet bad := s.measurableSet_biUnion (fun _ _ => window_meas _ _ _)
  have loss : round.real (E ∩ bad) ≤ 1/4 := by
    apply (measureReal_mono inter_subset_right (measure_ne_top _ _)).trans
    apply (measureReal_biUnion_finset_le s (fun i => window α w (p i))).trans
    apply (Finset.sum_le_sum (fun i _ => window_bound ha.le hw (p i))).trans
    simpa using small
  change 1/2 ≤ round.real (E \ bad)
  linarith only [measureReal_inter_add_sdiff (μ := round) (s := E) mb,live,loss]

/-- The analytic period is needed only when the actual circle meets P and
its entire w-neighborhood stays clear of every marked site. -/
theorem period_of_circles (hp : IsCompact P) (area : 3/4 ≤ round.real P)
    (ha : 0 < α) (hs : α ≤ 1/10) (hw : 0 ≤ w) (wa : w ≤ α)
    (small : (s.card:ℝ) * (2*α*w) ≤ 1/4)
    {g : Center → ℝ} (mg : Measurable g) (ig : Integrable g round)
    (period : ∀ z : Center, (∃ x ∈ P, inner ℝ z.val x.val = cos α) →
      (∀ x : Center, inner ℝ z.val x.val = cos α → ∀ i ∈ s, w < dist (p i).val x.val) →
      ∃ k : ℤ, |CapLip.average α g z| = |(k:ℝ)*(π/3)-2*π*cos α|) :
    Period α g := by
  refine ⟨mg,ig,clean P s p α w,clean_meas hp,clean_mass hp area ha hs hw small,?_⟩
  rintro z ⟨⟨x,hx,l,u⟩,safez⟩
  apply period z ⟨x,hx,le_antisymm u l⟩
  intro y hy i hi
  by_contra! near
  apply safe_clear safez hi
  have c := height_bounds (p i) z
  have rp : 0 ≤ CapLip.radius α := Real.sqrt_nonneg _
  have eq : dist z.val y.val = CapLip.radius α := by
    apply (sq_eq_sq₀ dist_nonneg rp).mp
    rw [CapLip.dist_sq,CapLip.radius_sq,hy]
  have d := CapLip.radius_le ha.le
  have d₁ := dist_triangle (p i).val y.val z.val
  rw [dist_comm y.val z.val,eq] at d₁
  have d₂ := dist_triangle z.val (p i).val y.val
  rw [eq,dist_comm z.val (p i).val] at d₂
  have big := pow_le_pow_left₀ dist_nonneg (d₁.trans (add_le_add near le_rfl)) 2
  have l₁ := mul_le_mul_of_nonneg_left d hw
  have l₃ := mul_le_mul_of_nonneg_left wa hw
  change _ ≤ height (p i) z ∧ height (p i) z ≤ _
  refine ⟨max_le c.1 ?_,le_min c.2 ?_⟩
  · unfold height
    linarith only [big,CapLip.dist_sq (p i) z,CapLip.radius_sq α,l₁,l₃,mul_nonneg ha.le hw]
  · unfold height
    have aux : dist (p i).val z.val^2 ≥ (CapLip.radius α-w)^2 ∨ CapLip.radius α ≤ w := by
      rcases le_total (CapLip.radius α) w with e|e
      · exact Or.inr e
      exact Or.inl (pow_le_pow_left₀ (sub_nonneg.mpr e) (by linarith only [d₂,near]) 2)
    rcases aux with e|e
    · linarith only [e,CapLip.dist_sq (p i) z,CapLip.radius_sq α,l₁,sq_nonneg w,mul_nonneg ha.le hw]
    · linarith only [pow_le_pow_left₀ rp e 2,CapLip.radius_sq α,l₃,
        CapLip.dist_sq (p i) z,sq_nonneg (dist (p i).val z.val),mul_nonneg ha.le hw]

end Thomson.DyadicGeo
