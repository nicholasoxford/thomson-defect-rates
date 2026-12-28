module

public import AbelRestore
public import AbelArcOrigin
public import AbelExtend
public import ProjectionBridge

@[expose] public section

/-! Inverse on the interval [0,L] in the original radial variable. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

def weights (h : ℝ) (w : ℝ → ℝ) (s : ℝ) := w (psi h (√s))

def liftRad (h L : ℝ) (w : ℝ → ℝ) (y : ℝ) :=
  restored (extendedSlope h (L^2)) (extendedCurve h (L^2)) (weights h w) (L^2) (y^2)

variable {w : ℝ → ℝ} {h L y u : ℝ}

theorem psi_cont (h : ℝ) : Continuous (psi h) :=
  (continuous_const.mul
    (continuous_arcsin.comp ((continuous_const.mul continuous_id').div_const _))).div_const _

theorem psi_pos (hh : 0 < h) (hy : 0 < y) : 0 < psi h y := by
  unfold psi
  exact div_pos (mul_pos two_pos (arcsin_pos.mpr (by positivity))) hh

theorem psi_le_max (hh : 0 < h) (y : ℝ) : psi h y ≤ π/h :=
  div_le_div_of_nonneg_right (by linarith only [arcsin_le_pi_div_two (h*y/2)]) hh.le

theorem psi_increases (hh : 0 < h) : Monotone (psi h) := by
  intro x y le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (arcsin_le_arcsin
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le hh.le) two_pos.le))
    two_pos.le) hh.le


theorem psi_ge (hh : 0 < h) (hy : 0 < y) (sm : h^2*y^2 < 4) : y ≤ psi h y := by
  have small : h*y/2 ≤ 1 := by nlinarith [sq_nonneg (h*y-2)]
  have le := sin_le (arcsin_nonneg.mpr (by positivity : 0 ≤ h*y/2))
  rw [sin_arcsin (by linarith [mul_pos hh hy]) small] at le
  rw [psi,le_div_iff₀ hh]
  linarith only [le]

theorem psi_xi (hh : 0 < h) (hu : u ∈ Ioo (0:ℝ) (π/h)) :
    0 < xi h u ∧ psi h (xi h u) = u := by
  have a : 0 < h*u/2 := half_pos (mul_pos hh hu.1)
  have b : h*u/2 < π/2 := by linarith only [(lt_div_iff₀ hh).mp hu.2]
  refine ⟨div_pos (mul_pos two_pos (sin_pos_of_pos_of_lt_pi a (by linarith))) hh,?_⟩
  unfold psi xi
  rw [show h*(2*sin (h*u/2)/h)/2 = sin (h*u/2) by field_simp,
    arcsin_sin (by linarith) b.le]
  field_simp


theorem weights_cont (hh : 0 < h) (c : ContinuousOn w (Ioi 0)) :
    ContinuousOn (weights h w) (Ioi 0) :=
  c.comp ((psi_cont h).comp continuous_sqrt).continuousOn
    (fun _ ht => psi_pos hh (sqrt_pos.mpr ht))

theorem weights_sq (h : ℝ) (w : ℝ → ℝ) (hy : 0 ≤ y) :
    weights h w (y^2) = w (psi h y) := by rw [weights,sqrt_sq hy]


end Thomson.Email
