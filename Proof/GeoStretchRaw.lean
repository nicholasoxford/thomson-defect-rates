module

public import GeoFrameRaw
public import GeoSpinExtension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Smoothness and metric invariance of the raw stretch
-/
noncomputable section
namespace Thomson.DyadicGeo.Frame
open SourceKernel Real

variable {x : Point} {Y Z : Development}

theorem raw_eq (h : ∀ u v, coeff Y x u v = coeff Z x u v) (a : Fin 3 × Fin 3) :
    raw Y a x = raw Z a x := by
  simp only [raw,det,trace,gram,h]

theorem gram_two (c : ContDiffAt ℝ 3 Y x) (a b : Fin 3) :
    ContDiffAt ℝ 2 (fun p => gram Y p a b) x := by
  have f (i) : ContDiffAt ℝ 2 (fun p => fderiv ℝ Y p (generator i p)) x :=
    (c.fderiv_right (by norm_num)).clm_apply (generator_smooth i).contDiffAt
  have re (i) : ContDiffAt ℝ 2 (fun p => (fderiv ℝ Y p (generator i p)).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x (f i)
  have im (i) : ContDiffAt ℝ 2 (fun p => (fderiv ℝ Y p (generator i p)).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x (f i)
  exact ((re a).mul (re b)).add ((im a).mul (im b))

theorem trace_two (c : ContDiffAt ℝ 3 Y x) :
    ContDiffAt ℝ 2 (trace Y) x :=
  ContDiffAt.sum (f := fun i p => gram Y p i i) fun i _ => gram_two c i i

theorem det_two (c : ContDiffAt ℝ 3 Y x) : ContDiffAt ℝ 2 (det Y) x := by
  have g := gram_two c
  refine (((trace_two c).pow 2).sub ?_).div_const 2
  refine ContDiffAt.sum (f := fun i p => ∑ k, gram Y p i k * gram Y p k i) fun i _ => ?_
  exact ContDiffAt.sum (f := fun k p => gram Y p i k * gram Y p k i)
    fun k _ => (g i k).mul (g k i)

theorem raw_two (c : ContDiffAt ℝ 3 Y x) (tr : 0 < trace Y x) (d : 0 < det Y x)
    (a : Fin 3 × Fin 3) : ContDiffAt ℝ 2 (raw Y a) x := by
  have m : ContDiffAt ℝ 2 (fun p => metric p a.1 a.2) x :=
    (generator_smooth a.1).contDiffAt.inner ℝ (generator_smooth a.2).contDiffAt
  have s := (det_two c).sqrt d.ne'
  have pos : 0 < trace Y x + 2 * √(det Y x) := by positivity
  have u := ((trace_two c).add ((contDiffAt_const (c := (2:ℝ))).mul s)).sqrt pos.ne'
  exact (((((trace_two c).mul m).sub (gram_two c a.1 a.2)).add (s.mul m)).div u
    (sqrt_pos_of_pos pos).ne').sub m

end Thomson.DyadicGeo.Frame
