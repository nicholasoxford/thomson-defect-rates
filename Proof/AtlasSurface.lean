module

public import AtlasTubes

@[expose] public section

/-!
# Turning cells with shared boundaries into disjoint cells

Assign every point on a boundary to the least indexing cell that contains
it. The union is unchanged pointwise. All restricted measures stay the
same because the intersections are null.
-/
noncomputable section
namespace Thomson.Competitor
open Real MeasureTheory Set RoundCenter Filter
attribute [local instance] sphereMeas sphereBorel

def surfaceCost (C : ℝ) := scale^2 + 16*(4*(π*C))

theorem surfaceCost_nn {C : ℝ} (hc : 0 ≤ C) : 0 ≤ surfaceCost C := by
  unfold surfaceCost
  positivity

structure Surface (n k : ℕ) (D C : ℝ) where
  point : Fin k → Center
  patch : Fin k → Set Center
  d : Center → ℝ
  size : 0 < n
  bound_D : 0 ≤ D
  bound_C : 0 ≤ C
  inj : Function.Injective point
  meas : ∀ i, MeasurableSet (patch i)
  overlap : ∀ i j, i ≠ j → area n (patch i ∩ patch j) = 0
  mass : ∀ i, area n (patch i) = 1
  continuous : Continuous d
  nonneg : ∀ z, 0 ≤ d z
  lip : ∀ y z, d y ≤ d z + radius n * dist y z
  diameter : ∀ i z, z ∈ patch i → radius n * dist z (point i) ≤ D
  thick : ∀ i, 1 ≤ d (point i)
  cover : ∀ z, D < d z → ∃ i, z ∈ patch i
  tubes : TubeData n d C

namespace Surface

variable {n k : ℕ} {D C : ℝ} (a : Surface n k D C)

theorem ae_cell (i : Fin k) : disjointed a.patch i =ᵐ[area n] a.patch i := by
  have away : ∀ᵐ z ∂area n, ∀ j : Fin k, j < i → z ∉ a.patch i ∩ a.patch j := by
    apply ae_all_iff.mpr
    intro j
    by_cases h : j < i
    · simp only [h,true_implies,ae_iff,not_not,ofPred_mem_eq]
      exact a.overlap i j (ne_of_gt h)
    · simp [h]
  filter_upwards [away] with z hz
  apply propext
  refine ⟨fun h => disjointed_subset _ _ h,fun h => ?_⟩
  rw [disjointed_eq_inter_compl]
  exact ⟨h,mem_iInter₂.mpr fun j hj h' => hz j hj ⟨h,h'⟩⟩

def cells : Cells n k D (surfaceCost C) where
  sites := a.point
  centers := a.point
  cell := disjointed a.patch
  d := a.d
  size := a.size
  bound_D := a.bound_D
  inj := a.inj
  meas i := by
    rw [disjointed_eq_inter_compl]
    exact (a.meas i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => (a.meas j).compl)
  disj := disjoint_disjointed _
  mass i := (measure_congr (a.ae_cell i)).trans (a.mass i)
  continuous := a.continuous
  nonneg := a.nonneg
  lip := a.lip
  diameter i z h := a.diameter i z (disjointed_subset _ _ h)
  thick := a.thick
  cover z hz := by
    rw [← mem_iUnion, iUnion_disjointed]
    exact mem_iUnion.mpr (a.cover z hz)
  area_error := atlas_area a.size a.bound_C a.continuous a.nonneg a.tubes

theorem cells_restrict (i : Fin k) :
    (area n).restrict (a.cells.cell i) = (area n).restrict (a.patch i) :=
  Measure.restrict_congr_set (a.ae_cell i)

end Surface
end Thomson.Competitor

