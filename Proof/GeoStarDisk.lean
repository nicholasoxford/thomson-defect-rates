module

public import GeoStarCocycle
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-!
# An equilateral development of a covered spherical disk

Contract the closed chord cap to its center by normalized straight lines.
The cap fits into a hemisphere, so normalization is well defined and the
entire homotopy stays in the cap. Pulling back the clean-ball transitions
then gives locally constant frames on the terminal slice. The resulting
planar map agrees near every point with a single rigid motion of each
available star chart.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Set Filter Topology FineStar

def chordCap (v : Point) (r : ℝ) : Set Point := {p | ‖p‖ = 1 ∧ dist v p ≤ r}

theorem chordCap_compact (v : Point) (r : ℝ) : IsCompact (chordCap v r) := by
  have h : IsClosed (chordCap v r) :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le (continuous_const.dist continuous_id') continuous_const)
  refine (isCompact_closedBall (0 : Point) 1).of_isClosed_subset h ?_
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hp.1.le

private abbrev Time := Set.Icc (0 : ℝ) 1
private def start : Time := ⟨0,le_rfl,zero_le_one⟩
private def finish : Time := ⟨1,zero_le_one,le_rfl⟩

private theorem contraction {v : Point} {r : ℝ} (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hs : r ≤ 1) :
    ∃ H : Time × chordCap v r → Point, Continuous H ∧ (∀ a, H a ∈ chordCap v r) ∧
      (∀ p, H (start,p) = v) ∧ ∀ p, H (finish,p) = p.val := by
  let b := 1-r^2/2
  have bp : 0 < b := by
    unfold b
    linarith only [pow_le_pow_left₀ hr hs 2]
  have near (q : Point) (hq : ‖q‖ = 1) : dist v q ≤ r ↔ b ≤ inner ℝ v q := by
    rw [← sq_le_sq₀ dist_nonneg hr,dist_eq_norm,norm_sub_sq_real,hv,hq]
    unfold b
    constructor <;> intro h <;> linarith only [h]
  let P := fun a : Time × chordCap v r => (1-a.1.val) • v + a.1.val • a.2.val
  have cp : Continuous P := ((continuous_const.sub (continuous_fst.subtype_val)).smul
    continuous_const).add (continuous_fst.subtype_val.smul continuous_snd.subtype_val)
  have one (a : Time × chordCap v r) : ‖P a‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr a.1.property.2),
      Real.norm_of_nonneg a.1.property.1,hv,a.2.property.1]
    linarith
  have above (a : Time × chordCap v r) : b ≤ inner ℝ v (P a) := by
    rw [show P a = (1-a.1.val) • v + a.1.val • a.2.val from rfl,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    have low := (near _ a.2.property.1).mp a.2.property.2
    have bb : b ≤ 1 := by unfold b; linarith only [sq_nonneg r]
    linarith only [mul_le_mul_of_nonneg_left low a.1.property.1,
      mul_le_mul_of_nonneg_left bb (sub_nonneg.mpr a.1.property.2)]
  have pos (a : Time × chordCap v r) : 0 < ‖P a‖ := by
    apply norm_pos_iff.mpr
    intro bad
    have low := above a
    rw [bad,inner_zero_right] at low
    exact bp.not_ge low
  refine ⟨fun a => ‖P a‖⁻¹ • P a,(cp.norm.inv₀ fun a => (pos a).ne').smul cp,?_,?_,?_⟩
  · intro a
    have unit : ‖‖P a‖⁻¹ • P a‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos a).le),inv_mul_cancel₀ (pos a).ne']
    refine ⟨unit,(near _ unit).mpr ?_⟩
    rw [real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ (pos a)]
    exact (mul_le_of_le_one_right bp.le (one a)).trans (above a)
  · intro p
    simp [P,start,hv]
  · intro p
    simp [P,finish,p.property.1]

variable {n : ℕ} {x : Config n} {η : ℝ} {I : Type*}
    {v : I → Fin n} {y : I → Fin 6 → Fin n} {φ : I → Fin 6 → ℝ}
    (cycle : ∀ i, Cycle x η (v i) (y i) (φ i))
    (inj : Function.Injective v)
    (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100)

/-- The frames are recorded with their common transition table so two
disk developments can be compared on any connected overlap. -/
def Aligned (x : Config n) (v : I → Fin n) (y : I → Fin 6 → Fin n)
    (D : I → I → SixthMotion) (K : Set Point) (Y : K → ℂ) : Prop :=
  ∃ A : K → I → SixthMotion,
    (∀ (p : K) i, p.val ∈ starBall x (v i) → ∀ᶠ q in 𝓝 p, A q i = A p i) ∧
    (∀ (p : K) i j, p.val ∈ starBall x (v i) → p.val ∈ starBall x (v j) →
      A p i * D i j = A p j) ∧
    ∀ (p : K) i, p.val ∈ starBall x (v i) →
      Y p = (A p i).act (Cycle.chart x (v i) (y i) p.val)

theorem develop_with_transitions {D : I → I → SixthMotion}
    (coc : Cocycles (fun i => starBall x (v i)) D)
    (move : ∀ p i j, p ∈ starBall x (v i) → p ∈ starBall x (v j) →
      Cycle.chart x (v i) (y i) p = (D i j).act (Cycle.chart x (v j) (y j) p))
    {o : Point} {r : ℝ} (ho : ‖o‖ = 1) (hr : 0 ≤ r) (hs : r ≤ 1)
    (cover : ∀ p ∈ chordCap o r, ∃ i, dist (x (v i)) p < 7/10*spacing n) :
    ∃ Y : chordCap o r → ℂ, Aligned x v y D (chordCap o r) Y := by
  obtain ⟨H,ch,inside,zero,last⟩ := contraction ho hr hs
  let U (t : Time) (i : I) :=
    {p : chordCap o r | dist (x (v i)) (H (t,p)) < 7/10*spacing n}
  have op (i : I) : IsOpen {a : Time × chordCap o r | a.2 ∈ U a.1 i} :=
    isOpen_lt (continuous_const.dist ch) continuous_const
  have all (t : Time) (p : chordCap o r) : ∃ i, p ∈ U t i := cover _ (inside (t,p))
  have cocU (t : Time) : Cocycles (U t) D := by
    intro p i j k hi hj hk
    have u := (inside (t,p)).1
    exact coc _ i j k ⟨u,hi⟩ ⟨u,hj⟩ ⟨u,hk⟩
  have anchor : ∃ i, ∀ p, p ∈ U start i := by
    obtain ⟨i,hi⟩ := cover o ⟨ho,by simpa only [dist_self] using hr⟩
    refine ⟨i,fun p => ?_⟩
    change dist (x (v i)) (H (start,p)) < _
    rwa [zero]
  let : CompactSpace (chordCap o r) := isCompact_iff_compactSpace.mp (chordCap_compact o r)
  let : PreconnectedSpace Time := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨A,localA,matchA⟩ := frameChoice_of_contraction U D op all cocU start finish anchor
  have mem (p : chordCap o r) (i : I) :
      p ∈ U finish i ↔ dist (x (v i)) p.val < 7/10*spacing n := by
    change dist (x (v i)) (H (finish,p)) < _ ↔ _
    rw [last]
  choose k hk using all finish
  let Y (p : chordCap o r) := (A p (k p)).act (Cycle.chart x (v (k p)) (y (k p)) p.val)
  have eval (p : chordCap o r) (i : I) (hi : p ∈ U finish i) :
      Y p = (A p i).act (Cycle.chart x (v i) (y i) p.val) := by
    unfold Y
    rw [move p.val (k p) i ⟨p.property.1,(mem _ _).mp (hk p)⟩ ⟨p.property.1,(mem _ _).mp hi⟩,
      ← SixthMotion.mul_act,matchA p (k p) i (hk p) hi]
  exact ⟨Y,A,fun p i hi => localA p i ((mem p i).mpr hi.2),
    fun p i j hi hj => matchA p i j ((mem p i).mpr hi.2) ((mem p j).mpr hj.2),
    fun p i hi => eval p i ((mem p i).mpr hi.2)⟩

include cycle inj unit tol small in
theorem develop_disk {o : Point} {r : ℝ} (ho : ‖o‖ = 1) (hr : 0 ≤ r) (hs : r ≤ 1)
    (cover : ∀ p ∈ chordCap o r, ∃ i, dist (x (v i)) p < 7/10*spacing n) :
    ∃ Y : chordCap o r → ℂ,
      ∀ (p : chordCap o r) i, dist (x (v i)) p.val < 7/10*spacing n →
        ∃ A : SixthMotion, ∀ᶠ q in 𝓝 p, Y q = A.act (Cycle.chart x (v i) (y i) q.val) := by
  obtain ⟨D,_,coc,move⟩ := star_transitions cycle inj unit tol small
  obtain ⟨Y,A,localA,_,eval⟩ := develop_with_transitions coc move ho hr hs cover
  refine ⟨Y,?_⟩
  intro p i hi
  refine ⟨A p i,?_⟩
  have opened : IsOpen {q : chordCap o r | dist (x (v i)) q.val < 7/10*spacing n} :=
    isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const
  filter_upwards [opened.mem_nhds (x := p) hi,localA p i ⟨p.property.1,hi⟩] with q hq same
  rw [eval q i ⟨q.property.1,hq⟩,same]

end Thomson.DyadicGeo
