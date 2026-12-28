module

public import AtlasMatch
public import AtlasLocal
public import AtlasTangent

@[expose] public section

/-!
# A local window with a controlled differential

The input to a window consists entirely of distances and tangency
estimates, with an injective match of local labels. All signed energy
errors, including contributions outside the match, are consequences.
-/
noncomputable section
namespace Thomson.Competitor
open Planar Real MeasureTheory

variable {n k : ℕ} {D S L T J : ℝ} {q : Cells n k D S} {i : Fin k} {a : Param q L}

def midFactor (L : ℝ) := 100000*(16*L^2)^4

theorem midFactor_nn (L : ℝ) : 0 ≤ midFactor L := by unfold midFactor; positivity

structure Window (a : Param q L) (i : Fin k) (T J : ℝ) where
  strain : Strain
  det : strain.det = 1
  small : strain.norm2 ≤ 1/16
  cost : strain.norm2 ≤ T / depth q i ^ 2
  linear : Vec →ₗ[ℝ] Point
  metric : ∀ x, ‖linear x‖^2 = quad strain x
  bounded : ∀ᵐ x ∂centered, ‖linear x‖ ≤ L/2
  localSet : Finset Index
  label : Index → Fin k
  distinct : Set.InjOn label localSet
  curved : ∀ j ∈ (localSet.image label)ᶜ, max (4*L) (depth q i/J) ≤ spacing q i j
  planar : ∀ v ∉ localSet, max (12*L) (depth q i/J) ≤ nodeRadius v
  near : ∀ v ∈ localSet, nodeRadius v ≤ 12*L →
    NearMetric a i (label v) linear v (L^2 / depth q i ^ 2)
  range : ∀ v ∈ localSet, 12*L < nodeRadius v → L*(depth q i ^ 2)⁻¹ * nodeRadius v ≤ 1/12
  tangent : ∀ v ∈ localSet, 12*L < nodeRadius v → ∀ᵐ z : Vec × Vec ∂centered.prod centered,
    Tangency (ray n (a.map i) z.1) (ray n (a.map (label v)) z.2)
      (linear (node v)) (linear z.1) (linear z.2) (nodeRadius v) L (depth q i ^ 2)⁻¹

namespace Window

variable (w : Window a i T J)

theorem middle (hL : 2 ≤ L) {v : Index} (hv : v ∈ w.localSet) (far : 12*L < nodeRadius v) :
    |entry q i (w.label v) - term centered w.strain (node v)| ≤
      midFactor L * (depth q i ^ 2)⁻¹ * (nodeRadius v ^ 3)⁻¹ := by
  let := centered_prob
  apply a.comparison w.metric w.small w.det
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (a.paths i),
    Measure.quasiMeasurePreserving_snd.ae (a.paths (w.label v)),
    Measure.quasiMeasurePreserving_fst.ae w.bounded,
    Measure.quasiMeasurePreserving_snd.ae w.bounded, w.tangent v hv far] with z px py bx by' t
  exact px.some.compare_tangent py.some hL far.le (by positivity) (w.range v hv far)
    (planar_node_bounds w.linear w.metric w.small v) bx by' t

def total (D L J : ℝ) := max (max (nearFactor L * L^2) (midFactor L))
    (max (outsideCost D J (remoteFactor L)) (planeCost J (remoteFactor L)))

theorem total_nn (D L J : ℝ) : 0 ≤ total D L J :=
  (midFactor_nn _).trans ((le_max_right _ _).trans (le_max_left _ _))

theorem inside (hL : 2 ≤ L) {v : Index} (hv : v ∈ w.localSet) :
    entry q i (w.label v) ≤ term centered w.strain (node v)
      + (total D L J / depth q i ^ 2) * chargeWeight v := by
  rw [add_comm,← sub_le_iff_le_add]
  apply (le_abs_self _).trans
  by_cases near : nodeRadius v ≤ 12*L
  · have hm : nearFactor L * L^2 ≤ total D L J :=
      (le_max_left _ _).trans (le_max_left _ _)
    refine (a.near_entry w.metric w.small w.det (by linarith : 1 ≤ L)
      (by positivity) near (w.near v hv near)).trans ?_
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm (sq_nonneg _))
      (chargeWeight_nonneg v)
  · have hm : midFactor L ≤ total D L J := (le_max_right _ _).trans (le_max_left _ _)
    have weight : (nodeRadius v ^ 3)⁻¹ ≤ chargeWeight v := by
      rw [chargeWeight,← inv_pow]
      exact le_add_of_nonneg_right (by split <;> norm_num)
    refine (w.middle hL hv (lt_of_not_ge near)).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) weight
      (inv_nonneg.mpr (pow_nonneg (nodeRadius_nonneg v) _))
      (mul_nonneg (total_nn _ _ _) (by positivity))

def matchRow (hL : 2 ≤ L) (hJ : 0 < J) (w : Window a i T J) :
    MatchRow q i (total D L J) T where
  strain := w.strain
  det := w.det
  small := w.small
  cost := w.cost
  localSet := w.localSet
  label := w.label
  distinct := w.distinct
  inside _ hv := w.inside hL hv
  outside := by
    have h : outsideCost D J (remoteFactor L) ≤ total D L J :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact (a.remote (by linarith) hJ w.curved).trans
      (div_le_div_of_nonneg_right h (sq_nonneg _))
  tail := by
    have h : planeCost J (remoteFactor L) ≤ total D L J :=
      (le_max_right _ _).trans (le_max_right _ _)
    have lim : 0 < depth q i := zero_lt_one.trans_le (q.thick i)
    have le : 1 ≤ L := by linarith
    have b := w.bounded.mono (fun x hx => hx.trans (by linarith only [hL] : L/2 ≤ L))
    refine (neg_le_neg (div_le_div_of_nonneg_right h (sq_nonneg (depth q i)))).trans ?_
    exact plane_remote w.linear w.metric w.small w.det le hJ b lim
      (fun v hv => w.planar v hv)

end Window
end Thomson.Competitor

