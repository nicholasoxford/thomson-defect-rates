module

public import GeoStarCompatible
public import GeoStarContinuous
public import GeoCollar

@[expose] public section

/-!
# Simultaneous continuous developments on anchored disks

The centers excluded by the marking rule need no charts. Choose the clean
fans and the transition table once for the configuration. Every closed
chord cap of radius at most one with an anchor and the prescribed mark
clearance then has a continuous development. Using the same table for all
caps allows comparison by Aligned.transition on each connected overlap.
-/
noncomputable section
namespace Thomson.DyadicGeo
open FineStar RadialStars Filter Topology

variable {n : ℕ} {η : ℝ}

theorem Aligned.continuous {I : Type*} {x : Config n}
    {v : I → Fin n} {y : I → Fin 6 → Fin n} {φ : I → Fin 6 → ℝ}
    {D : I → I → SixthMotion} {K : Set Point} {Y : K → ℂ}
    (h : Aligned x v y D K Y)
    (cycles : ∀ i, Cycle x η (v i) (y i) (φ i))
    (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100)
    (cover : ∀ p ∈ K, ∃ i, p ∈ starBall x (v i)) : Continuous Y := by
  obtain ⟨A,loc,_,agree⟩ := h
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i,hi⟩ := cover p.val p.property
  have op : IsOpen {q : K | dist (x (v i)) q.val < 7/10*spacing n} :=
    isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const
  have near : ∀ᶠ q : K in 𝓝 p, q.val ∈ starBall x (v i) := by
    filter_upwards [op.mem_nhds (x := p) hi.2] with q hq
    obtain ⟨_,hu⟩ := cover q.val q.property
    exact ⟨hu.1,hq⟩
  have sub : Tendsto (fun q : K => q.val) (𝓝 p) (𝓝[starBall x (v i)] p.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,near⟩
  have point : ContinuousAt (fun q : K => Cycle.chart x (v i) (y i) q.val) p :=
    ((cycles i).chart_continuous unit tol small p.val hi).tendsto.comp sub
  have cont : ContinuousAt (fun q : K => (A p i).act (Cycle.chart x (v i) (y i) q.val)) p :=
    (continuousAt_const.mul point).add continuousAt_const
  apply cont.congr_of_eventuallyEq
  filter_upwards [near, loc p i hi] with q hq he
  rw [agree q i hq,he]

abbrev Unmarked (x : Config n) (η : ℝ) := {i : Fin n // i ∉ marked x η}

theorem develop_anchored (x : Ground n) (hn : 0 < n) (tol : η ≤ 1/100000)
    (small : spacing n ≤ 1/100) :
    ∃ (y : Unmarked x.val η → Fin 6 → Fin n)
      (φ : Unmarked x.val η → Fin 6 → ℝ)
      (D : Unmarked x.val η → Unmarked x.val η → SixthMotion),
      (∀ i, Cycle x.val η i.val (y i) (φ i)) ∧
      Cocycles (fun i => starBall x.val i.val) D ∧
      ∀ (o : Center) (r : ℝ), 0 ≤ r → r ≤ 1 →
        (∀ q : Center, dist o.val q.val ≤ r →
          ∀ i ∈ marked x.val η, 3*h n ≤ dist (x.val i) q.val) →
        (∃ q : Center, dist o.val q.val ≤ r ∧ ∃ i, dist (x.val i) q.val < 7/10*spacing n) →
        (∀ p ∈ chordCap o.val r, ∃ i : Unmarked x.val η, p ∈ starBall x.val i.val) ∧
        ∃ Y : chordCap o.val r → ℂ,
          Continuous Y ∧ Aligned x.val Subtype.val y D (chordCap o.val r) Y := by
  have unit := x.property.1.2
  have top : η ≤ 1/1000 := by linarith
  have clean := (FineStar.marked_cycles unit top (by linarith)).2
  choose y φ cycles using fun i : Unmarked x.val η => clean i.val i.property
  obtain ⟨D,_,coc,move⟩ := star_transitions (v := Subtype.val) cycles
    Subtype.val_injective unit tol small
  refine ⟨y,φ,D,cycles,coc,?_⟩
  intro o r hr hs avoid anchor
  have cov := propagate (x := x) hn small top (small_cap_connected o hr hs) avoid anchor
  have cover : ∀ p ∈ chordCap o.val r, ∃ i : Unmarked x.val η, p ∈ starBall x.val i.val := by
    intro p hp
    obtain ⟨i,hi,near⟩ := cov ⟨p,hp.1⟩ hp.2
    exact ⟨⟨i,hi⟩,hp.1,near⟩
  have near : ∀ p ∈ chordCap o.val r, ∃ i : Unmarked x.val η,
      dist (x.val i.val) p < 7/10*spacing n := by
    intro p hp
    obtain ⟨i,hi⟩ := cover p hp
    exact ⟨i,hi.2⟩
  obtain ⟨Y,hY⟩ := develop_with_transitions coc move o.property hr hs near
  exact ⟨cover,Y,hY.continuous cycles unit tol small cover,hY⟩

end Thomson.DyadicGeo

namespace Thomson.DyadicGeo
open Set

private theorem cap_threshold {v p : Point} {r : ℝ}
    (hv : ‖v‖ = 1) (hp : ‖p‖ = 1) (hr : 0 ≤ r) :
    dist v p ≤ r ↔ 1-r^2/2 ≤ inner ℝ v p := by
  rw [← sq_le_sq₀ dist_nonneg hr,dist_eq_norm,norm_sub_sq_real,hv,hp]
  constructor <;> intro h <;> linarith only [h]

/-- Intersections are radial images of convex intersections in the unit
ball, even when the two disks have different centers and radii. -/
theorem chordCap_inter {v w : Point} {r s : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsPreconnected (chordCap v r ∩ chordCap w s) := by
  let S := {p : Point | ‖p‖ ≤ 1 ∧ 1-r^2/2 ≤ inner ℝ v p ∧ 1-s^2/2 ≤ inner ℝ w p}
  have lin (q : Point) : IsLinearMap ℝ (fun p => inner ℝ q p) :=
    ⟨fun _ _ => inner_add_right _ _ _,fun _ _ => real_inner_smul_right _ _ _⟩
  have cv : Convex ℝ S := by
    have h : Convex ℝ {p : Point | ‖p‖ ≤ 1} := by
      simpa only [Metric.closedBall,dist_zero_right] using
        (convex_closedBall (0 : Point) (1:ℝ))
    exact h.inter ((convex_halfSpace_ge (lin v) _).inter (convex_halfSpace_ge (lin w) _))
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp cv.isPreconnected
  have br : 0 < 1-r^2/2 := by linarith only [pow_le_pow_left₀ hr hr' 2]
  have bs : 0 < 1-s^2/2 := by linarith only [pow_le_pow_left₀ hs hs' 2]
  have pos (p : S) : 0 < ‖p.val‖ := by
    apply norm_pos_iff.mpr
    intro e
    have a : 1-r^2/2 ≤ inner ℝ v p.val := p.property.2.1
    rw [e,inner_zero_right] at a
    exact br.not_ge a
  let F (p : S) := ‖p.val‖⁻¹ • p.val
  have cf : Continuous F :=
    (continuous_subtype_val.norm.inv₀ fun p => (pos p).ne').smul continuous_subtype_val
  have eq : chordCap v r ∩ chordCap w s = range F := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨p,hp.1.1.le,(cap_threshold hv hp.1.1 hr).mp hp.1.2,
        (cap_threshold hw hp.1.1 hs).mp hp.2.2⟩,?_⟩
      change ‖p‖⁻¹ • p = p
      rw [hp.1.1,inv_one,one_smul]
    · rintro ⟨p,rfl⟩
      have unit : ‖F p‖ = 1 := by
        rw [show F p = ‖p.val‖⁻¹ • p.val from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos p).le),
          inv_mul_cancel₀ (pos p).ne']
      refine ⟨⟨unit,(cap_threshold hv unit hr).mpr ?_⟩,
        ⟨unit,(cap_threshold hw unit hs).mpr ?_⟩⟩
      · rw [show F p = ‖p.val‖⁻¹ • p.val from rfl,real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ (pos p)]
        exact (mul_le_of_le_one_right br.le p.property.1).trans p.property.2.1
      · rw [show F p = ‖p.val‖⁻¹ • p.val from rfl,real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ (pos p)]
        exact (mul_le_of_le_one_right bs.le p.property.1).trans p.property.2.2
  rw [eq]
  exact isPreconnected_range cf

theorem Aligned.disk_transition {n : ℕ} {I : Type*} {x : Config n}
    {v : I → Fin n} {y : I → Fin 6 → Fin n} {D : I → I → SixthMotion}
    {o u : Point} {r s : ℝ} {Y : chordCap o r → ℂ} {Z : chordCap u s → ℂ}
    (hY : Aligned x v y D (chordCap o r) Y) (hZ : Aligned x v y D (chordCap u s) Z)
    (ho : ‖o‖ = 1) (hu : ‖u‖ = 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (cover : ∀ p ∈ chordCap o r, ∃ i, p ∈ starBall x (v i)) :
    ∃ T : SixthMotion, ∀ p (hp : p ∈ chordCap o r) (hq : p ∈ chordCap u s),
      Y ⟨p,hp⟩ = T.act (Z ⟨p,hq⟩) := by
  let K := chordCap o r ∩ chordCap u s
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp
    (chordCap_inter ho hu hr hr' hs hs')
  let f (p : K) : chordCap o r := ⟨p.val,p.property.1⟩
  let g (p : K) : chordCap u s := ⟨p.val,p.property.2⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  have cg : Continuous g := continuous_subtype_val.subtype_mk _
  obtain ⟨T,e⟩ := hY.transition hZ cf cg (fun _ => rfl) (fun p => cover p.val p.property.1)
  exact ⟨T,fun p hp hq => e ⟨p,hp,hq⟩⟩

end Thomson.DyadicGeo
