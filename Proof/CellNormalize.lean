module

public import Competitor
public import CellKernel

@[expose] public section

/-!
# Extending the planar estimate to arbitrary small strains

Divide the metric I+g by the square root of its determinant. This keeps
the Frobenius error under control and extracts a scalar factor from each
Coulomb kernel. Its first-order term is minus one fourth of the trace.
The homogeneity steps apply even when the integral or the sum is zero.
-/

noncomputable section
namespace Thomson.Competitor.Planar

open Real MeasureTheory

private def rescaled (g : Strain) (d : ℝ) : Strain :=
  ⟨(1+g.a)/d - 1, g.b/d, (1+g.c)/d - 1⟩

private theorem rescaled_det (g : Strain) {d : ℝ} (hd : 0 < d) (eq : d^2 = g.det) :
    (rescaled g d).det = 1 := by
  simp only [rescaled, Strain.det]
  field_simp
  unfold Strain.det at eq
  linarith only [eq]

private theorem rescaled_kernel (g : Strain) {d : ℝ} (hd : 0 < d) (x : Vec) :
    kernel g x = (√d)⁻¹ * kernel (rescaled g d) x := by
  have h : quad g x = d * quad (rescaled g d) x := by
    simp only [quad, rescaled]
    field_simp
    ring
  change (√(quad g x))⁻¹ = (√d)⁻¹ * (√(quad (rescaled g d) x))⁻¹
  rw [h, Real.sqrt_mul hd.le, mul_inv_rev, mul_comm]

private theorem rescaled_term (μ : Measure Vec) (g : Strain) {d : ℝ} (hd : 0 < d) (v : Vec) :
    term μ g v = (√d)⁻¹ * term μ (rescaled g d) v := by
  simp only [term, rescaled_kernel g hd, integral_const_mul]
  ring

private theorem rescaled_J (μ : Measure Vec) (a : ℝ) (g : Strain) {d : ℝ} (hd : 0 < d) :
    J μ a g = (√d)⁻¹ * J μ a (rescaled g d) := by
  simp only [J, rescaled_term μ g hd, tsum_mul_left]

private theorem det_remainder (g : Strain) :
    |g.det - 1 - g.tr| ≤ g.norm2 / 2 := by
  unfold Strain.det Strain.tr Strain.norm2
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (g.a+g.c)],
    by linarith only [sq_nonneg (g.a-g.c), sq_nonneg g.b]⟩

private theorem det_control {g : Strain} (hg : g.norm2 ≤ 1/1024) :
    1/2 ≤ g.det ∧ (g.det-1)^2 ≤ 5*g.norm2 := by
  have b : g.tr^2 ≤ 2*g.norm2 := by
    unfold Strain.tr Strain.norm2
    linarith only [sq_nonneg (g.a-g.c), sq_nonneg g.b]
  have c : (g.det - 1 - g.tr)^2 ≤ g.norm2 / 2 := by
    rw [← sq_abs]
    have h := mul_self_le_mul_self (abs_nonneg _) (det_remainder g)
    have h' := mul_le_mul_of_nonneg_right hg g.norm2_nonneg
    linarith only [h,h',g.norm2_nonneg]
  have h : (g.det-1)^2 ≤ 5*g.norm2 := by
    linarith only [b,c,sq_nonneg (g.det-1-2*g.tr)]
  exact ⟨by linarith only [hg,h,sq_nonneg (g.det-1/2)], h⟩

private theorem sqrt_error {x : ℝ} (hx : 0 ≤ x) :
    (√x - 1)^2 ≤ (x-1)^2 := by
  have a : 1 ≤ (√x + 1)^2 := by
    linarith only [sq_nonneg (√x), Real.sqrt_nonneg x]
  calc
    _ ≤ (√x - 1)^2 * (√x + 1)^2 := le_mul_of_one_le_right (sq_nonneg _) a
    _ = _ := by rw [← mul_pow, show (√x - 1)*(√x + 1) = x - 1 by
      linarith only [Real.sq_sqrt hx]]

private theorem rescaled_norm2 (g : Strain) {d : ℝ} (hd : 0 < d) (lo : 1/2 ≤ d^2)
    (b : (d-1)^2 ≤ 5*g.norm2) : (rescaled g d).norm2 ≤ 44*g.norm2 := by
  have h : d^2 * (rescaled g d).norm2 = (g.a + 1 - d)^2 + 2*g.b^2 + (g.c + 1 - d)^2 := by
    simp only [rescaled, Strain.norm2]
    field_simp
    ring
  have h' : d^2 * (rescaled g d).norm2 ≤ 2*g.norm2 + 4*(d-1)^2 := by
    rw [h, Strain.norm2]
    linarith only [sq_nonneg (g.a+d-1), sq_nonneg (g.c+d-1), sq_nonneg g.b]
  linarith only [h',b,mul_le_mul_of_nonneg_right lo (rescaled g d).norm2_nonneg]

private theorem factor_bound {d : ℝ} (hd : 0 < d) (lo : 1/2 ≤ d^2) :
    (√d)⁻¹ ≤ 2 := by
  have b : 1/4 ≤ d := by
    by_contra! bad
    have le := mul_self_le_mul_self hd.le bad.le
    linarith only [lo,le]
  have c : 1/2 ≤ √d := (Real.le_sqrt (by norm_num) hd.le).mpr (by linarith)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith only [c]

/-- Resolve the fourth root one square root at a time. The nonlinear
terms are squares, and only the determinant remainder has unknown sign. -/
private theorem factor_error (g : Strain) {d : ℝ} (hd : 0 < d) (eq : d^2 = g.det)
    (hi : (√d)⁻¹ ≤ 2) (b : (d-1)^2 ≤ 5*g.norm2) :
    |(√d)⁻¹ - 1 + g.tr / 4| ≤ 14*g.norm2 := by
  have h : (√d)⁻¹ - 1 + g.tr/4 = (√d)⁻¹ * (√d-1)^2 + (√d-1)^2/2 +
      (d-1)^2/4 - (g.det - 1 - g.tr)/4 := by
    have a : (√d)⁻¹ * (√d-1)^2 = (√d)⁻¹ - 2 + √d := by
      have hp : 0 < √d := by positivity
      field_simp
      ring
    rw [a]
    linarith only [eq, Real.sq_sqrt hd.le]
  have tr := abs_le.mp (det_remainder g)
  have lo := mul_nonneg (by positivity : 0 ≤ (√d)⁻¹) (sq_nonneg (√d-1))
  have up := mul_le_mul_of_nonneg_right hi (sq_nonneg (√d-1))
  apply abs_le.mpr
  constructor
  · linarith only [h,tr.2,lo,sq_nonneg (√d-1),sq_nonneg (d-1),g.norm2_nonneg]
  · linarith only [h,tr.1,up,sqrt_error hd.le,b,g.norm2_nonneg]

theorem unrestricted_taylor {μ : Measure Vec} {a D : ℝ} (hD : 0 ≤ D)
    (hJ : ∀ g : Strain, g.norm2 ≤ 1/16 → g.det = 1 →
      J μ a g ≤ J μ a Strain.zero + D*g.norm2) :
    ∃ δ B : ℝ, ∃ w : Strain, 0 < δ ∧ 0 ≤ B ∧ ∀ g : Strain, g.norm2 ≤ δ →
      J μ a g ≤ J μ a Strain.zero + w.lin g + B*g.norm2 := by
  let E := J μ a Strain.zero
  let w : Strain := ⟨-E/4, 0, -E/4⟩
  refine ⟨1/1024,14*|E| + 88*D,w,by norm_num,by positivity,?_⟩
  intro g hg
  let d := √g.det
  have hc := det_control hg
  have pos : 0 < g.det := lt_of_lt_of_le (by norm_num) hc.1
  have hd : 0 < d := Real.sqrt_pos.mpr pos
  have eq : d^2 = g.det := Real.sq_sqrt pos.le
  have lo : 1/2 ≤ d^2 := eq.symm ▸ hc.1
  have b : (d-1)^2 ≤ 5*g.norm2 := (sqrt_error pos.le).trans hc.2
  have hn := rescaled_norm2 g hd lo b
  have small : (rescaled g d).norm2 ≤ 1/16 := by linarith only [hn,hg]
  have hi := factor_bound hd lo
  have rem : ((√d)⁻¹ - 1 + g.tr/4) * E ≤ 14*g.norm2 * |E| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (factor_error g hd eq hi b) (abs_nonneg _)
  have posS : 0 ≤ (√d)⁻¹ := by positivity
  have bound : (√d)⁻¹ * (D*(rescaled g d).norm2) ≤ 2*(D*(44*g.norm2)) :=
    mul_le_mul hi (mul_le_mul_of_nonneg_left hn hD)
      (mul_nonneg hD (rescaled g d).norm2_nonneg) (by norm_num)
  have lin : w.lin g = -E*g.tr/4 := by
    simp only [w,Strain.lin,Strain.tr]
    ring
  have main := mul_le_mul_of_nonneg_left (hJ _ small (rescaled_det g hd eq)) posS
  rw [rescaled_J μ a g hd, lin]
  change (√d)⁻¹ * J μ a (rescaled g d) ≤ E + -E*g.tr/4 + (14*|E|+88*D)*g.norm2
  change (√d)⁻¹ * J μ a (rescaled g d) ≤ (√d)⁻¹ * (E + D*(rescaled g d).norm2) at main
  linarith only [main,bound,rem]

end Thomson.Competitor.Planar
