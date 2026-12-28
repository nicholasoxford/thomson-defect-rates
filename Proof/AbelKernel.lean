module

public import AbelParam
public import AbelError

@[expose] public section

/-! The positive correction kernel for inverse Abel projection.
The singular beta weight stays fixed when differentiating.
-/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

def averagedError (P : ℝ → ℝ) (x y : ℝ) :=
  ∫ t in Ioo (0:ℝ) 1, betaKernel 0 1 t * slopeError P (x+t*(y-x)) y

def averagedLoss (P Q : ℝ → ℝ) (x y : ℝ) :=
  ∫ t in Ioo (0:ℝ) 1, betaKernel 0 1 t * ((1-t) * slopeLoss P Q (x+t*(y-x)) y)

def inverseKernel (P Q : ℝ → ℝ) (x y : ℝ) := averagedLoss P Q x y / π

variable {P Q : ℝ → ℝ}

theorem inverseKernel_nonneg (hp : ∀ r, 0 < P r) (hq : ∀ r, 0 ≤ Q r) (x y : ℝ) :
    0 ≤ inverseKernel P Q x y := by
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioo fun t ht => ?_) pi_pos.le
  exact mul_nonneg (by unfold betaKernel; positivity)
    (mul_nonneg (sub_nonneg.mpr ht.2.le) (slopeLoss_nonneg _ _ hp hq))

theorem averagedLoss_cont (cp : Continuous P) (cq : Continuous Q) (hp : ∀ r, 0 < P r) :
    Continuous (Function.uncurry (averagedLoss P Q)) := by
  apply beta_continuous (F := fun p : ℝ × ℝ => fun t =>
    (1-t) * slopeLoss P Q (p.1+t*(p.2-p.1)) p.2)
  have u : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1+p.2*(p.1.2-p.1.1),p.1.2)) := by fun_prop
  exact (continuous_const.sub continuous_snd).mul
    ((continuous_uncurry_slopeLoss cp cq hp).comp u)

theorem inverseKernel_cont (cp : Continuous P) (cq : Continuous Q) (hp : ∀ r, 0 < P r) :
    Continuous (Function.uncurry (inverseKernel P Q)) :=
  (averagedLoss_cont cp cq hp).div_const _


theorem averagedError_deriv (d : ∀ r, HasDerivAt P (Q r) r) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) (x y : ℝ) :
    HasDerivAt (fun z => averagedError P z y) (-averagedLoss P Q x y) x := by
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  let F (z t : ℝ) := slopeError P (z+t*(y-z)) y
  let D (z t : ℝ) := -((1-t)*slopeLoss P Q (z+t*(y-z)) y)
  have u : Continuous (fun p : ℝ × ℝ => (p.1+p.2*(y-p.1), y)) := by fun_prop
  have cf : Continuous (Function.uncurry F) := (continuous_uncurry_slopeError cp hp).comp u
  have cd : Continuous (Function.uncurry D) := ((continuous_const.sub continuous_snd).mul
    ((continuous_uncurry_slopeLoss cp cq hp).comp u)).neg
  have der (z t : ℝ) : HasDerivAt (fun w => F w t) (D z t) z := by
    have lin := (hasDerivAt_id' z).add (((hasDerivAt_id' z).const_sub y).const_mul t)
    apply ((slopeError_deriv _ y d cq hp).comp z lin).congr_deriv
    unfold D
    simp only [Pi.add_apply]
    ring
  apply (beta_derivative cf cd der x).congr_deriv
  simp only [D,mul_neg,integral_neg,averagedLoss]


theorem integrated_inverseKernel (d : ∀ r, HasDerivAt P (Q r) r) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) {x y : ℝ} (lt : x < y) :
    (∫ z in Ioo x y, betaKernel x y z * slopeError P z y) =
      π * ∫ z in Ioo x y, inverseKernel P Q z y := by
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  have derr (z : ℝ) : HasDerivAt (fun w => -averagedError P w y)
      (averagedLoss P Q z y) z := by
    exact (averagedError_deriv d cq hp z y).neg.congr_deriv (neg_neg _)
  have ct : Continuous (fun z => averagedLoss P Q z y) :=
    (averagedLoss_cont cp cq hp).comp (continuous_id'.prodMk continuous_const)
  have diag : averagedError P y y = 0 := by simp [averagedError,slopeError_diag]
  rw [beta_map lt (fun z => slopeError P z y)]
  change averagedError P x y = π * ∫ z in Ioo x y, averagedLoss P Q z y / π
  rw [integral_div, mul_div_cancel₀ _ pi_ne_zero,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le lt.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => derr z)
      (ct.intervalIntegrable x y),diag]
  ring

end Thomson.Email

