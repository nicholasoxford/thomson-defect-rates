module

public import CircleCount
public import CapLip
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Counting failed probe rings by actual uncovered spherical area.
All area is probability area, and all distances are chords. -/
noncomputable section
namespace Thomson.CircleSix
open Real MeasureTheory RoundCenter
open scoped Classical
local instance circleMeas : MeasurableSpace Center := borel Center
local instance circleBor : BorelSpace Center := ⟨rfl⟩
variable {n : ℕ} {x : Config n}

theorem scale_bounds : 38/10*h n ≤ spacing n ∧ spacing n ≤ 383/100*h n := by
  have rt : 173/100 ≤ √3 ∧ √3 ≤ 1733/1000 := by
    constructor <;> nlinarith only [sqrt_nonneg 3,sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have a : 38/10 ≤ √(8*π/√3) := by
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [rt.2,pi_gt_d2]
  have b : √(8*π/√3) ≤ 383/100 := by
    apply (sqrt_le_iff).mpr
    refine ⟨by norm_num, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith only [rt.1,pi_lt_d2]
  have nn : 0 ≤ h n := by unfold h; positivity
  exact ⟨mul_le_mul_of_nonneg_right a nn,mul_le_mul_of_nonneg_right b nn⟩

def holes (x : Config n) : Set Center :=
  {y | ∀ j, 305/100 * h n < dist (x j) y.val}

theorem holes_measurable (x : Config n) : MeasurableSet (holes x) := by
  unfold holes
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  exact measurableSet_lt measurable_const (continuous_const.dist continuous_subtype_val).measurable

def disk (n : ℕ) (z : Center) : Set Center := closedCap z.val (1-(h n/100)^2/2)

theorem disk_measurable (z : Center) : MeasurableSet (disk n z) := closedCap_measurable _ _

theorem disk_mass (hn : 0 < n) (z : Center) :
    round.real (disk n z) = (h n)^2/40000 := by
  have hpos := h_pos hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have bound : (h n)^2 ≤ 1 := by
    linarith only [Trade.scale_eq hn,mul_le_mul_of_nonneg_left hn' (sq_nonneg (h n))]
  unfold disk
  rw [closed_mass z.property (by linarith) (by nlinarith [sq_nonneg (h n)])]
  ring

theorem choose_centers (unit : ∀ i, ‖x i‖ = 1) :
    ∃ z : Fin n → Center, ∀ i ∈ misses x, dist (x i) (z i).val = 82/100*spacing n ∧
      ∀ j, 81/100*spacing n < dist (x j) (z i).val := by
  have witness (i : Fin n) : ∃ z : Center, i ∈ misses x →
      dist (x i) z.val = 82/100*spacing n ∧ ∀ j, 81/100*spacing n < dist (x j) z.val := by
    by_cases fail : i ∈ misses x
    · have neg := (Finset.mem_filter.mp fail).2.2
      unfold Ring at neg
      push Not at neg
      obtain ⟨z,hz,d,far⟩ := neg
      exact ⟨⟨z,hz⟩,fun _ => ⟨d,far⟩⟩
    · exact ⟨⟨x i,unit i⟩,fun hi => (fail hi).elim⟩
  choose z ok using witness
  exact ⟨z,ok⟩

variable {z : Fin n → Center}

theorem overlap (hyp : ∀ i ∈ misses x, dist (x i) (z i).val = 82/100*spacing n ∧
    ∀ j, 81/100*spacing n < dist (x j) (z i).val) (y : Center) :
    ∑ i ∈ misses x, (disk n (z i)).indicator (fun _ => (1:ℝ)) y ≤
      (holes x).indicator (fun _ => (125:ℝ)) y := by
  let s := (misses x).filter (fun i => y ∈ disk n (z i))
  have hits (i : Fin n) (hi : i ∈ s) : i ∈ misses x ∧ dist (z i).val y.val ≤ h n/100 := by
    obtain ⟨bad,inside⟩ := Finset.mem_filter.mp hi
    change 1-(h n/100)^2/2 ≤ inner ℝ (z i).val y.val at inside
    refine ⟨bad,(sq_le_sq₀ dist_nonneg (by unfold h; positivity)).mp ?_⟩
    linarith only [inside,CapLip.dist_sq (z i) y]
  simp only [Set.indicator_apply,Finset.sum_boole]
  change (s.card : ℝ) ≤ if y ∈ holes x then 125 else 0
  by_cases live : s.Nonempty
  · obtain ⟨a,ha⟩ := live
    have pos := h_pos a.pos
    have lo := (scale_bounds (n := n)).1
    have hy : y ∈ holes x := by
      intro j
      obtain ⟨bad,near⟩ := hits a ha
      linarith only [lo,pos,near,(hyp a bad).2 j,dist_triangle_right (x j) (z a).val y.val]
    rw [ite_eq_left hy]
    have card : s.card ≤ 125 := by
      refine Marking.gridPacking x y.val _ (Marking.positive_spacing a) ?_ ?_
      · intro i hi
        obtain ⟨bad,near⟩ := hits i hi
        linarith only [lo,pos,near,(hyp i bad).1,dist_triangle (x i) (z i).val y.val]
      · intro i hi j _ ne
        exact apart (Finset.mem_filter.mp (hits i hi).1).2.1 ne
    exact_mod_cast card
  · rw [Finset.not_nonempty_iff_eq_empty.mp live,Finset.card_empty,Nat.cast_zero]
    split <;> norm_num


theorem count_misses (unit : ∀ i, ‖x i‖ = 1) (hn : 0 < n) :
    ((misses x).card : ℝ) ≤ 5000000 * (n:ℝ) * round.real (holes x) := by
  obtain ⟨z,hz⟩ := choose_centers unit
  let f := fun (i : Fin n) => (disk n (z i)).indicator (fun _ => (1:ℝ))
  have good (i : Fin n) (_ : i ∈ misses x) : Integrable (f i) round :=
    (integrable_const _).indicator (disk_measurable _)
  have right : Integrable ((holes x).indicator (fun _ => (125:ℝ))) round :=
    (integrable_const _).indicator (holes_measurable _)
  have cmp := integral_mono (integrable_finsetSum (misses x) good) right (overlap hz)
  rw [integral_finsetSum _ good,integral_indicator_const _ (holes_measurable x),
    smul_eq_mul] at cmp
  simp only [f,integral_indicator_const _ (disk_measurable _),disk_mass hn,smul_eq_mul,mul_one,
    Finset.sum_const,nsmul_eq_mul] at cmp
  have times := mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg (α := ℝ) n)
  linarith only [times,congrArg (fun t => ((misses x).card:ℝ)*t) (Trade.scale_eq hn)]

theorem cost_area (x : Ground n) (hn : 0 < n) (small : spacing n ≤ 1/100)
    {R : Fin n → ℝ} (row : RowBound x.val R) :
    Trade.cost n x ≤ 126 * (∑ i, R i) + (n:ℝ)*round.real (holes x.val)/8000 := by
  apply (cost_total x small row).trans
  unfold Trade.cap
  linarith only [count_misses x.property.1.2 hn]

end Thomson.CircleSix
