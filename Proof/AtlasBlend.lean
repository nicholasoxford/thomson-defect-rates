module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Regularized transition at a change of lattice translation

Use the signed position from the tip, the normal position, and a
positive regularization radius. The third coordinate ensures the
formula remains smooth at the tip.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Real Filter Topology Metric
open scoped ContDiff

abbrev Space := ℝ × ℝ × ℝ
def square (x : Space) := x.1^2+x.2.1^2+x.2.2^2
def step (x : Space) : ℝ := smoothTransition (1/2+x.1/√(square x))

theorem pos {x : Space} (h : x ≠ 0) : 0 < square x := by
  by_contra! neg
  apply h
  unfold square at neg
  have a := sq_nonneg x.1
  have b := sq_nonneg x.2.1
  have c := sq_nonneg x.2.2
  exact Prod.ext (sq_eq_zero_iff.mp (by linarith only [a,b,c,neg] : x.1^2 = 0))
    (Prod.ext (sq_eq_zero_iff.mp (by linarith only [a,b,c,neg] : x.2.1^2 = 0))
      (sq_eq_zero_iff.mp (by linarith only [a,b,c,neg] : x.2.2^2 = 0)))

theorem smooth {x : Space} (h : x ≠ 0) (k : ℕ) : ContDiffAt ℝ k step x := by
  have s : ContDiffAt ℝ k square x := by unfold square; fun_prop
  unfold step
  apply smoothTransition.contDiffAt.comp x
  exact contDiffAt_const.add (contDiffAt_fst.div (s.sqrt (pos h).ne')
    (sqrt_pos_of_pos (pos h)).ne')


theorem scale (a : ℝ) (ha : 0 < a) (x : Space) : step (a • x) = step x := by
  have eq : square (a • x) = a^2 * square x := by
    simp only [square,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [step,step,eq,sqrt_mul (sq_nonneg a),sqrt_sq ha.le,Prod.smul_fst,
    smul_eq_mul,mul_div_mul_left _ _ ha.ne']

theorem fixed {x : Space} (h : x ≠ 0)
    (wide : x.2.1^2+x.2.2^2 ≤ 3*x.1^2) :
    (x.1 ≤ 0 → step x = 0) ∧ (0 ≤ x.1 → step x = 1) := by
  have p := sqrt_pos_of_pos (pos h)
  have bd : √(square x) ≤ 2*|x.1| := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_abs]
    unfold square
    linarith only [wide]
  constructor
  · intro neg
    apply smoothTransition.zero_of_nonpos
    rw [abs_of_nonpos neg] at bd
    suffices x.1/√(square x) ≤ -(1/2) by linarith only [this]
    exact (div_le_iff₀ p).mpr (by linarith only [bd])
  · intro hp
    apply smoothTransition.one_of_one_le
    rw [abs_of_nonneg hp] at bd
    suffices 1/2 ≤ x.1/√(square x) by linarith only [this]
    exact (le_div_iff₀ p).mpr (by linarith only [bd])

theorem dilate (a : ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => step (a • y)) =
    fun x => a^k • iteratedFDeriv ℝ k step (a • x) := by
  induction k with
  | zero => ext; simp
  | succ k ih =>
    ext x v
    rw [iteratedFDeriv_succ_eq_comp_left,iteratedFDeriv_succ_eq_comp_left,ih]
    have eq : (fun x => a^k • iteratedFDeriv ℝ k step (a • x)) =
        a^k • (fun x => iteratedFDeriv ℝ k step (a • x)) := rfl
    rw [eq, fderiv_const_smul_field (𝕜 := ℝ) (f := fun z : Space => iteratedFDeriv ℝ k step (a • z)) (a^k)]
    simp only [Function.comp_apply,Pi.smul_apply,
      continuousMultilinearCurryLeftEquiv_symm_apply,smul_apply,
      fderiv_comp_smul,smul_smul,← pow_succ]


theorem uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space, x ≠ 0 →
      ‖iteratedFDeriv ℝ k step x‖ ≤ C/‖x‖^k := by
  have co : ContinuousOn (iteratedFDeriv ℝ k step) (sphere (0 : Space) 1) := by
    intro x hx
    have ne : x ≠ 0 := by
      intro eq
      rw [eq,mem_sphere,dist_self] at hx
      exact zero_ne_one hx
    exact ((smooth ne k).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨C,hi⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn co
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx
  have p := norm_pos_iff.mpr hx
  let z := ‖x‖⁻¹ • x
  have hz : z ∈ sphere (0 : Space) 1 := by
    rw [mem_sphere,dist_zero_right,show z = ‖x‖⁻¹ • x from rfl,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
  have eq := congrFun (dilate ‖x‖ k) z
  rw [show (fun y => step (‖x‖ • y)) = step from funext (scale _ p),
    show ‖x‖ • z = x from smul_inv_smul₀ p.ne' x] at eq
  have h := hi z hz
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos p _)] at h
  exact (le_div_iff₀' (pow_pos p _)).mpr (h.trans (le_max_right _ _))

end Thomson.Competitor.Cylinder.Blend

