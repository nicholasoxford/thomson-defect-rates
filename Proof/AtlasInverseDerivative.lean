module

public import AtlasPotential
public import AtlasPartial
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# Differentiating the matrix of an inverse mixed chart

The three scalar Hessian entries are evaluated in the original mixed box.
Their variations are measured there before composition with the label inverse.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open ContinuousLinearMap

structure ScalarAt (f : Grid → ℝ) (q : Grid) (a b : ℝ) : Prop where
  diff : DifferentiableAt ℝ f q
  size : |f q| ≤ a
  slope : ‖fderiv ℝ f q‖ ≤ b

namespace ScalarAt
variable {f g : Grid → ℝ} {q : Grid} {a b c d : ℝ}

theorem sub (u : ScalarAt f q a b) (v : ScalarAt g q c d) :
    ScalarAt (fun p => f p - g p) q (a+c) (b+d) := by
  refine ⟨u.diff.sub v.diff,(abs_sub _ _).trans (add_le_add u.size v.size),?_⟩
  rw [fderiv_fun_sub u.diff v.diff]
  exact (norm_sub_le _ _).trans (add_le_add u.slope v.slope)

theorem mul (u : ScalarAt f q a b) (v : ScalarAt g q c d) :
    ScalarAt (fun p => f p * g p) q (a*c) (a*d+c*b) := by
  have ha := (abs_nonneg _).trans u.size
  have hc := (abs_nonneg _).trans v.size
  refine ⟨u.diff.mul v.diff,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul u.size v.size (abs_nonneg _) ha
  rw [fderiv_fun_mul u.diff v.diff]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul u.size v.slope (norm_nonneg _) ha)
    (mul_le_mul v.size u.slope (norm_nonneg _) hc)

theorem neg (u : ScalarAt f q a b) : ScalarAt (fun p => -f p) q a b := by
  refine ⟨u.diff.neg,by rw [abs_neg]; exact u.size,?_⟩
  rw [fderiv_fun_neg,norm_neg]
  exact u.slope

theorem inv (u : ScalarAt f q a b) (low : 1/4 ≤ f q) :
    ScalarAt (fun p => (f p)⁻¹) q 4 (16*b) := by
  have pos : 0 < f q := by linarith only [low]
  have bd : |(f q)⁻¹| ≤ 4 := by
    rw [abs_inv,abs_of_pos pos,inv_le_iff_one_le_mul₀ pos]
    linarith only [low]
  refine ⟨u.diff.inv pos.ne',bd,?_⟩
  have h := (hasFDerivAt_inv pos.ne').comp q u.diff.hasFDerivAt
  change ‖fderiv ℝ ((fun z : ℝ => z⁻¹) ∘ f) q‖ ≤ _
  rw [h.fderiv]
  refine (opNorm_comp_le _ _).trans (mul_le_mul ?_ u.slope (norm_nonneg _) (by norm_num))
  rw [norm_toSpanSingleton,norm_neg,Real.norm_eq_abs,←inv_pow,abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) bd 2).trans (by norm_num)

end ScalarAt

structure ChangesAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Grid → E) (q : Grid) (d : ℝ) : Prop where
  diff : DifferentiableAt ℝ f q
  slope : ‖fderiv ℝ f q‖ ≤ d

namespace ChangesAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Grid → E} {q : Grid} {a b : ℝ}

theorem mono (u : ChangesAt f q a) (e : a ≤ b) : ChangesAt f q b :=
  ⟨u.diff,u.slope.trans e⟩

theorem add (u : ChangesAt f q a) (v : ChangesAt g q b) :
    ChangesAt (fun x => f x + g x) q (a+b) := by
  refine ⟨u.diff.add v.diff,?_⟩
  rw [fderiv_fun_add u.diff v.diff]
  exact (norm_add_le _ _).trans (add_le_add u.slope v.slope)

theorem comp {r : Grid → Grid} (u : ChangesAt f (r q) a) (v : ChangesAt r q b) :
    ChangesAt (fun x => f (r x)) q (a*b) := by
  refine ⟨u.diff.comp q v.diff,?_⟩
  change ‖fderiv ℝ (f ∘ r) q‖ ≤ a*b
  rw [(u.diff.hasFDerivAt.comp q v.diff.hasFDerivAt).fderiv]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul u.slope v.slope (norm_nonneg _) ((norm_nonneg _).trans u.slope))

theorem congr (u : ChangesAt f q a) (h : Filter.EventuallyEq (nhds q) g f) :
    ChangesAt g q a :=
  ⟨u.diff.congr_of_eventuallyEq h,by rw [h.fderiv_eq]; exact u.slope⟩

theorem scalar {h : Grid → ℝ} {w : E} (u : ScalarAt h q a b) (d : ‖w‖ ≤ 1) :
    ChangesAt (fun x => h x • w) q b := by
  refine ⟨u.diff.smul_const w,?_⟩
  rw [fderiv_smul_const u.diff,norm_smulRight_apply]
  exact (mul_le_of_le_one_right (norm_nonneg _) d).trans u.slope

end ChangesAt

namespace MixedBox

private theorem mat_norm {a b c d : ℝ} (h : |a|+|b| ≤ 1) (k : |c|+|d| ≤ 1) :
    ‖mat a b c d‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  have row {s t : ℝ} (l : |s|+|t| ≤ 1) : |s*v.1+t*v.2| ≤ ‖v‖ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |s| *‖v‖ + |t| *‖v‖ := by
        simp only [Prod.norm_def,Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ ≤ _ := by rw [←add_mul]; exact mul_le_of_le_one_left (norm_nonneg _) l
  rw [mat_apply,Prod.norm_def,one_mul]
  exact max_le (by rw [Real.norm_eq_abs]; exact row h) (by rw [Real.norm_eq_abs]; exact row k)

private theorem mat_changes {f g h k : Grid → ℝ} {q : Grid} {a b c d A B C D : ℝ}
    (u : ScalarAt f q a A) (v : ScalarAt g q b B)
    (w : ScalarAt h q c C) (z : ScalarAt k q d D) :
    ChangesAt (fun p => mat (f p) (g p) (h p) (k p)) q (A+B+C+D) := by
  have eq : (fun p => mat (f p) (g p) (h p) (k p)) = fun p =>
      f p • mat 1 0 0 0 + g p • mat 0 1 0 0 + h p • mat 0 0 1 0 + k p • mat 0 0 0 1 := by
    funext p
    apply ContinuousLinearMap.ext
    intro x
    ext <;> simp [mat_apply]
  rw [eq]
  refine ChangesAt.add (ChangesAt.add (ChangesAt.add (ChangesAt.scalar u ?_)
    (ChangesAt.scalar v ?_)) (ChangesAt.scalar w ?_)) (ChangesAt.scalar z ?_)
  all_goals exact mat_norm (by norm_num) (by norm_num)

def inverseMat (a b c : ℝ) := mat ((a^2-b*c)/a) (c/a) (-b/a) (1/a)

theorem inverse_changes {f g h : Grid → ℝ} {q : Grid} {L : ℝ}
    (u : ScalarAt f q 7 L) (v : ScalarAt g q 7 L) (w : ScalarAt h q 7 L)
    (low : 1/4 ≤ f q) :
    ChangesAt (fun p => inverseMat (f p) (g p) (h p)) q (2000*L) := by
  have k := u.inv low
  have s := mat_changes (((u.mul u).sub (v.mul w)).mul k) (w.mul k) (v.neg.mul k) k
  simp only [inverseMat,div_eq_mul_inv,pow_two,one_mul]
  exact s.mono (by linarith only [(norm_nonneg _).trans u.slope])

end MixedBox
end Thomson.Competitor.Cylinder
