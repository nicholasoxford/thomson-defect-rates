module

public import AbelKernel
public import AbelRows
public import AbelInject

@[expose] public section

/-! An integral identity for the additional term in squared radial coordinates. -/
noncomputable section
namespace Thomson.Email
open Real MeasureTheory Set Filter Topology

def incRow (P F : ℝ → ℝ) (x y : ℝ) := slopeError P x y * F y
def incIntegrand (P Q F : ℝ → ℝ) (x y : ℝ) := inverseKernel P Q x y * F y
def increment (P Q F : ℝ → ℝ) (b x : ℝ) :=
  ∫ y in Ioo x b, incIntegrand P Q F x y

variable {P Q F : ℝ → ℝ} {a b : ℝ}

theorem incRow_cont (cp : Continuous P) (hp : ∀ r, 0 < P r)
    (cf : ContinuousOn F (Icc a b)) :
    ContinuousOn (Function.uncurry (incRow P F)) (Icc a b ×ˢ Icc a b) :=
  (continuous_uncurry_slopeError cp hp).continuousOn.mul
    (cf.comp continuous_snd.continuousOn (fun _ h => h.2))

theorem incIntegrand_cont (cp : Continuous P) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) (cf : ContinuousOn F (Icc a b)) :
    ContinuousOn (Function.uncurry (incIntegrand P Q F)) (Icc a b ×ˢ Icc a b) :=
  (inverseKernel_cont cp cq hp).continuousOn.mul
    (cf.comp continuous_snd.continuousOn (fun _ h => h.2))


theorem incRow_swapped (d : ∀ r, HasDerivAt P (Q r) r) (cq : Continuous Q)
    (hp : ∀ r, 0 < P r) (cf : ContinuousOn F (Icc a b)) (lt : a < b) :
    halfAbel b (halfRow b (incRow P F)) a =
      π * ∫ y in Ioo a b, ∫ x in Ioo a y, incIntegrand P Q F x y := by
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun r => (d r).continuousAt
  refine (triangle_swap lt (incRow_cont cp hp cf)).trans ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  simp only [incRow,incIntegrand,← mul_assoc,integral_mul_const]
  rw [integrated_inverseKernel d cq hp hy.1, mul_assoc]


theorem increment_nonneg (hp : ∀ r, 0 < P r) (hq : ∀ r, 0 ≤ Q r)
    (hf : ∀ y ∈ Ioo a b, 0 ≤ F y) : 0 ≤ increment P Q F b a :=
  setIntegral_nonneg measurableSet_Ioo fun y hy =>
    mul_nonneg (inverseKernel_nonneg hp hq a y) (hf y hy)

def restored (P Q F : ℝ → ℝ) (b x : ℝ) :=
  √(P x) * F x + increment P Q F b x

theorem restored_lower (hp : ∀ r, 0 < P r) (hq : ∀ r, 0 ≤ Q r)
    (ha : 1 ≤ P a) (fa : 0 ≤ F a) (hf : ∀ y ∈ Ioo a b, 0 ≤ F y) :
    F a ≤ restored P Q F b a := by
  have h1 : 1 ≤ √(P a) := by simpa using Real.sqrt_le_sqrt ha
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left fa h1) (increment_nonneg hp hq hf)

end Thomson.Email

