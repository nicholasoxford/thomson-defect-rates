module

public import AtlasSidePotential

@[expose] public section

/-!
# One translation on a whole edge neighborhood

The chosen index only depends on the reference point t along the
physical edge. Its primitive is used on a neighborhood of every mixed
point mapping into the indicated square. No constancy of the translations
across a change of interval is required.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar Blend Filter Topology Finset

namespace Blend
variable {s w γ L δ t : ℝ} {V : Grid → Grid} {H : ℕ → Grid → ℝ}

theorem edge_one_piece (d : Subdivision s w)
    (hv : Continuous V) (hw : 0 < w) (hL : 0 < L) (hg : 0 < γ)
    (thin : δ < w/8) (left : 2*L+δ < t) (right : t < s-2*L-δ)
    (away : ∀ i < d.count-1, δ + max δ γ ≤ |t-d.finish i|) :
    ∃ j < d.count, ∀ p, |(V p).1-t| ≤ δ → |(V p).2| ≤ δ →
      edge d L γ V H =ᶠ[𝓝 p] H j := by
  obtain ⟨j,hj,before,after⟩ := split_index (tip_separated d hw) hw t
  refine ⟨j,by have := d.pos; omega,?_⟩
  intro p x y
  have lo : 2*L < (V p).1 := by linarith only [left,(abs_le.mp x).1]
  have hi : (V p).1 < s-2*L := by linarith only [right,(abs_le.mp x).2]
  have flat := edge_plateau (H := H) (γ := γ) d hv hw hL (y.trans_lt thin) lo hi
  have g : 0 < max δ γ := hg.trans_le (le_max_right _ _)
  have gap (i : ℕ) (lim : i < d.count-1) : max δ γ ≤ |(V p).1-d.finish i| := by
    have diff := abs_sub_le t (V p).1 (d.finish i)
    rw [abs_sub_comm t (V p).1] at diff
    linarith only [diff,x,away i lim]
  have fixed : ∀ᶠ q in 𝓝 p, ∀ i ∈ range (d.count-1),
      weight (d.finish i) γ (V q) = if (V p).1 ≤ d.finish i then 0 else 1 := by
    rw [eventually_all_finset]
    intro i lim
    have a : 4 * max δ γ / 4 = max δ γ := by ring
    exact hv.continuousAt.eventually (far (w := 4 * max δ γ) (by positivity) hg
      (by rw [a]; exact le_max_right _ _) (by rw [a]; exact y.trans (le_max_left _ _))
      (by rw [a]; exact gap i (mem_range.mp lim)))
  refine flat.trans ?_
  filter_upwards [fixed] with q eq
  apply single _ _ hj
  · intro i lt
    have lim := lt_of_lt_of_le lt hj
    have b := before i lt
    have a := away i lim
    rw [abs_of_pos (sub_pos.mpr b)] at a
    rw [eq i (mem_range.mpr lim),ite_eq_right (by linarith only [a,g,(abs_le.mp x).1])]
  · intro i le lim
    have b := after i le lim
    have a := away i lim
    rw [abs_of_nonpos (sub_nonpos.mpr b)] at a
    rw [eq i (mem_range.mpr lim),ite_eq_left (by linarith only [a,g,(abs_le.mp x).2])]

end Blend

namespace Segment

/-- The first translation component remains within the positive-slope
branch margin, even after biased rounding. -/
theorem period_first {h : ℝ} (e : Segment h) (hh : 0 < h)
    {up : Bool} {i : Index} (hi : Rounded h (e.chord.aim h up) i) :
    |(h • node i).1| ≤ 3/40000 := by
  have lo : |e.lo| ≤ 28*(1/1000000) := (e.krange.solveU e.loX e.loY le_rfl).2
  have top : |e.hi| ≤ 28*(1/1000000) := (e.krange.solveU e.hiX e.hiY le_rfl).2
  have center : |e.u| ≤ 28*(1/1000000) := by
    unfold u
    exact abs_le.mpr ⟨by linarith only [abs_le.mp lo,abs_le.mp top],
      by linarith only [abs_le.mp lo,abs_le.mp top]⟩
  let k := if up then Chord.size*h else -(Chord.size*h)
  have pk : |k| = Chord.size*h := by
    have u : 0 < Chord.size := by unfold Chord.size; positivity
    unfold k
    split <;> simp [abs_of_pos (mul_pos u hh)]
  have gain := e.conditions.direction_gain.1
  have shift : |k * e.chord.direction.1| ≤ Chord.size*h := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) gain).trans_eq pk
  have change : |(h • node i).1 - (e.u-e.u₁+k*e.chord.direction.1)| ≤ h := hi.1
  unfold Chord.size at shift
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp center,abs_le.mp e.solve.2,abs_le.mp change,
    abs_le.mp shift,e.mesh]

end Segment
end Thomson.Competitor.Cylinder

