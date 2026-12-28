module

public import CompetitorNeutral

@[expose] public section

/-!
# The area error and the neutral-cell upper bound

All measures live on the unit sphere. Lengths used to compare cells, and
the row energy J, refer to the sphere dilated by R = √n/(2√π). The full
area then has mass n. The centers controlling the regularity scale may
differ from the selected sites.
-/

noncomputable section
namespace Thomson.Competitor
open MeasureTheory Real Set RoundCenter
open scoped ENNReal
attribute [local instance] sphereMeas sphereBorel

def scale : ℝ := 2 * √π
def radius (n : ℕ) := √(n:ℝ) / scale

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem radius_pos {n : ℕ} (hn : 0 < n) : 0 < radius n :=
  div_pos (by positivity) scale_pos

def row {k : ℕ} (n : ℕ) (x : Fin k → Center) (s : Fin k → Set Center) (i : Fin k) :=
  (∑ j, debit x (fun l => (area n).restrict (s l)) i j) / radius n

/-- Geometric data on a partial family of full cells. -/
structure Cells (n k : ℕ) (D S : ℝ) where
  sites : Fin k → Center
  centers : Fin k → Center
  cell : Fin k → Set Center
  d : Center → ℝ
  size : 0 < n
  bound_D : 0 ≤ D
  inj : Function.Injective sites
  meas : ∀ i, MeasurableSet (cell i)
  disj : Pairwise (Function.onFun Disjoint cell)
  mass : ∀ i, area n (cell i) = 1
  continuous : Continuous d
  nonneg : ∀ z, 0 ≤ d z
  lip : ∀ y z, d y ≤ d z + radius n * dist y z
  diameter : ∀ i z, z ∈ cell i → radius n * dist z (centers i) ≤ D
  thick : ∀ i, 1 ≤ d (centers i)
  cover : ∀ z, D < d z → ∃ i, z ∈ cell i
  area_error : (∫ z, ((1 + d z)^2)⁻¹ ∂area n) ≤ S * radius n

/-- The final row comparison at the dilated scale. -/
structure Rows (n k : ℕ) (C D L S : ℝ) extends Cells n k D S where
  bound_L : 0 ≤ L
  local_bound : ∀ i, row n sites cell i ≤ -scale * C + L / d (centers i)^2

def factor (C D L : ℝ) : ℝ := (L + scale * |C|) * (2+D)^2
def rate (C D L S : ℝ) : ℝ := factor C D L * S / scale^2

namespace Rows
variable {n k : ℕ} {C D L S : ℝ} (q : Rows n k C D L S)

def density (z : Center) := ∑ i, (q.cell i).indicator (fun _ => row n q.sites q.cell i) z

theorem density_in {z : Center} {i : Fin k} (hi : z ∈ q.cell i) :
    q.density z = row n q.sites q.cell i := by
  unfold density
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · intro j _ ne
    apply indicator_of_notMem
    exact fun hj => Set.disjoint_left.mp (q.disj ne) hj hi
  · simp

theorem density_out {z : Center} (hz : ¬∃ i, z ∈ q.cell i) : q.density z = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => hz ⟨i,hi⟩) _

theorem density_bound (z : Center) :
    q.density z + scale * C ≤ factor C D L * ((1 + q.d z)^2)⁻¹ := by
  have hd := q.bound_D
  have hl := q.bound_L
  have hs := scale_pos
  have hz := q.nonneg z
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  unfold factor
  by_cases inside : ∃ i, z ∈ q.cell i
  · obtain ⟨i, hi⟩ := inside
    have ht := q.thick i
    have pos : 0 < q.d (q.centers i) := zero_lt_one.trans_le ht
    have rel : 1 + q.d z ≤ (2+D) * q.d (q.centers i) := by
      nlinarith only [q.lip z (q.centers i), q.diameter i z hi,
        ht, mul_le_mul_of_nonneg_left ht hd]
    rw [q.density_in hi]
    have rr := q.local_bound i
    calc
      _ ≤ L / q.d (q.centers i)^2 * (1 + q.d z)^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [rr]) (sq_nonneg _)
      _ ≤ L / q.d (q.centers i)^2 * ((2+D) * q.d (q.centers i))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rel 2) (by positivity)
      _ = L * (2+D)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  · have small := le_of_not_gt (fun lt => inside (q.cover z lt))
    rw [q.density_out inside, zero_add]
    exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hs.le)
      (le_add_of_nonneg_left hl))
      (pow_le_pow_left₀ (by positivity) (by linarith only [small]) 2)
      (sq_nonneg _) (by positivity)

private theorem int_area : IsFiniteMeasure (area n) := by
  constructor
  simp [area]

theorem density_integral :
    (∫ z, q.density z + scale * C ∂area n) =
      (∑ i, row n q.sites q.cell i) + n * (scale * C) := by
  let := int_area (n := n)
  have ok (i : Fin k) (_ : i ∈ Finset.univ) :
      Integrable ((q.cell i).indicator (fun _ => row n q.sites q.cell i)) (area n) :=
    (integrable_const _).indicator (q.meas i)
  have unit (i : Fin k) :
      (∫ z, (q.cell i).indicator (fun _ => row n q.sites q.cell i) z ∂area n) =
        row n q.sites q.cell i := by
    rw [integral_indicator (q.meas i), setIntegral_const, measureReal_def, q.mass]
    simp
  unfold density
  rw [integral_add (integrable_finsetSum _ ok) (integrable_const _), integral_finsetSum _ ok,
    integral_const]
  simp only [unit]
  simp [measureReal_def, area]

theorem total :
    (∑ i, row n q.sites q.cell i) + n * (scale * C) ≤ factor C D L * (S * radius n) := by
  let := int_area (n := n)
  have h := q.continuous
  have hn (z) : (1 + q.d z)^2 ≠ 0 := by
    have := q.nonneg z
    positivity
  have good : Continuous (fun z => ((1+q.d z)^2)⁻¹) :=
    ((continuous_const.add h).pow 2).inv₀ hn
  have ok (i : Fin k) (_ : i ∈ Finset.univ) :
      Integrable ((q.cell i).indicator (fun _ => row n q.sites q.cell i)) (area n) :=
    (integrable_const _).indicator (q.meas i)
  have low : Integrable (fun z => q.density z + scale * C) (area n) :=
    (integrable_finsetSum _ ok).add (integrable_const _)
  have high := (Spherical.integrable (μ := area n) good).const_mul (factor C D L)
  have le := integral_mono low high q.density_bound
  rw [q.density_integral, integral_const_mul] at le
  have := scale_pos
  have := q.bound_L
  exact le.trans (mul_le_mul_of_nonneg_left q.area_error (by unfold factor; positivity))

include q in
theorem competitor :
    ∃ y : Config n, Feasible y ∧ Kernel.remainder y C ≤ rate C D L S * n := by
  obtain ⟨y,hy,price,_⟩ := (unitCells.of_sets q.cell q.meas q.disj q.mass).competitor
    q.sites q.inj
  refine ⟨y, hy, ?_⟩
  have hr := radius_pos q.size
  have high := mul_le_mul_of_nonneg_right q.total hr.le
  unfold row at high
  rw [← Finset.sum_div, add_mul, div_mul_cancel₀ _ hr.ne'] at high
  have norm : (n:ℝ) * (scale * C) * radius n = C * n * √(n:ℝ) := by
    unfold radius
    have := scale_pos
    field_simp
  have cost : factor C D L * (S * radius n) * radius n = rate C D L S * n := by
    unfold rate radius
    have := scale_pos
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [norm, cost] at high
  unfold Kernel.remainder
  linarith only [price, high]

end Rows
end Thomson.Competitor
