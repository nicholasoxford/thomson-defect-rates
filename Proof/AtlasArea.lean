module

public import CompetitorRows
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Summing the area error from tubular bounds

At distance at least √R the inverse-square weight is bounded by 1/R.
Closer to the cuts, moving from one layer to the next multiplies the
tubular bound by eight and divides the weight by sixteen. The geometric
sum is independent of the number of layers.
-/
noncomputable section
namespace Thomson.Competitor
open Real MeasureTheory Set RoundCenter
attribute [local instance] sphereMeas sphereBorel

private theorem locate_layer {x : ℝ} (hx : 0 ≤ x) (K : ℕ)
    (top : x < 4^(K+1)) :
    ∃ j : ℕ, j ≤ K ∧ x < 4^(j+1) ∧ 4^j ≤ 1+x := by
  induction K with
  | zero => exact ⟨0,le_rfl,top,by simpa using hx⟩
  | succ K ih =>
    by_cases low : x < 4^(K+1)
    · obtain ⟨j,hj,hi,lo⟩ := ih low
      exact ⟨j,hj.trans (Nat.le_succ K),hi,lo⟩
    · exact ⟨K+1,le_rfl,top,(le_of_not_gt low).trans (le_add_of_nonneg_left zero_le_one)⟩

private theorem layer_geometric (K : ℕ) : (∑ j ∈ Finset.range K, ((1:ℝ)/2)^j) ≤ 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (sum_le_hasSum _ (fun j _ => by positivity) h).trans (by norm_num)

theorem area_of_tubes {n : ℕ} (hn : 0 < n) {d : Center → ℝ} (cd : Continuous d)
    (nd : ∀ z, 0 ≤ d z) {C : ℝ} (hC : 0 ≤ C)
    (tubes : ∀ j : ℕ, (area n).real {z | d z < min (Real.sqrt (radius n)) ((4:ℝ)^j)} ≤
      C * radius n * 8^j) :
    (∫ z, ((1+d z)^2)⁻¹ ∂area n) ≤ (scale^2 + 16*C)*radius n := by
  let : IsFiniteMeasure (area n) := by constructor; simp [area]
  have hr := radius_pos hn
  let tube (j : ℕ) := {z | d z < min (√(radius n)) ((4:ℝ)^j)}
  have meas (j : ℕ) : MeasurableSet (tube j) := (isOpen_lt cd continuous_const).measurableSet
  let layer (j : ℕ) := (tube (j+1)).indicator (fun _ => ((16:ℝ)^j)⁻¹)
  have pos (j : ℕ) (z : Center) : 0 ≤ layer j z :=
    indicator_nonneg (fun _ _ => by positivity) _
  have int (j : ℕ) : Integrable (layer j) (area n) :=
    (integrable_const _).indicator (meas _)
  have cost (j : ℕ) :
      (∫ z, layer j z ∂area n) ≤ 8*C*radius n * ((1:ℝ)/2)^j := by
    unfold layer
    rw [integral_indicator_const _ (meas (j+1)), smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (tubes (j+1)) (by positivity)).trans_eq ?_
    rw [pow_succ,show (1:ℝ)/2 = 8*16⁻¹ by norm_num, mul_pow, inv_pow]
    ring
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (√(radius n)) (by norm_num : (1:ℝ) < 4)
  have bound (z : Center) :
      ((1+d z)^2)⁻¹ ≤ (radius n)⁻¹ + ∑ j ∈ Finset.range (K+1), layer j z := by
    by_cases h : d z < √(radius n)
    · have top : d z < 4^(K+1) := (h.trans hK).trans_le
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ K))
      obtain ⟨j,hj,hi,lo⟩ := locate_layer (nd z) K top
      have inside : z ∈ tube (j+1) := lt_min h hi
      have pick : layer j z ≤ ∑ a ∈ Finset.range (K+1), layer a z :=
        Finset.single_le_sum (f := fun a => layer a z) (fun a _ => pos a z)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      apply le_add_of_nonneg_of_le (by positivity)
      refine le_trans ?_ pick
      rw [show layer j z = ((16:ℝ)^j)⁻¹ from indicator_of_mem inside _]
      apply inv_anti₀ (by positivity)
      rw [show (16:ℝ) = 4^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) lo 2
    · apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun j _ => pos j z)
      apply inv_anti₀ hr
      have hle := (le_of_not_gt h).trans (le_add_of_nonneg_left zero_le_one)
      exact (Real.sq_sqrt hr.le).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) hle 2)
  have nz (z : Center) : (1+d z)^2 ≠ 0 := by
    have := nd z
    positivity
  have ct : Continuous (fun z => ((1+d z)^2)⁻¹) :=
    ((continuous_const.add cd).pow 2).inv₀ nz
  have parts (j : ℕ) (_ : j ∈ Finset.range (K+1)) := int j
  have total := integral_mono (Spherical.integrable ct)
    ((integrable_const (radius n)⁻¹).add (integrable_finsetSum _ parts)) bound
  simp only [Pi.add_apply] at total
  rw [integral_add (integrable_const _) (integrable_finsetSum _ parts),
    integral_finsetSum _ parts, integral_const, smul_eq_mul] at total
  have mass : (area n).real univ = (n:ℝ) := by simp [measureReal_def, area]
  have bulk : (n:ℝ) * (radius n)⁻¹ = scale^2*radius n := by
    unfold radius
    have hs := scale_pos
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have near := Finset.sum_le_sum (s := Finset.range (K+1)) (fun j _ => cost j)
  rw [← Finset.mul_sum] at near
  rw [mass, bulk] at total
  have est := near.trans (mul_le_mul_of_nonneg_left (layer_geometric _) (by positivity))
  linarith only [total, est]

end Thomson.Competitor

