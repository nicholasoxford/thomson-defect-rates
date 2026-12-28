module

public import GeoTorsion
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Oriented differentials of actual local maps

We use extensions constant on short radial segments. Every map is
twice continuously differentiable near its base point. The equality
of the two mixed derivatives follows from this regularity.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Filter Topology

abbrev Development := Point → ℂ

structure MapGerm (Y : Development) (p : Point) : Prop where
  smooth : ContDiffAt ℝ 2 Y p
  radial : ∀ᶠ s : ℝ in 𝓝 1, Y (s • p) = Y p

variable {Y Z : Development} {p : Point}

theorem MapGerm.first (h : MapGerm Y p) : HasFDerivAt Y (fderiv ℝ Y p) p :=
  (h.smooth.differentiableAt (by norm_num)).hasFDerivAt

theorem MapGerm.second (h : MapGerm Y p) :
    HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) p) p :=
  ((h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

theorem MapGerm.tangent (h : MapGerm Y p) : fderiv ℝ Y p p = 0 := by
  have c : HasDerivAt (fun s : ℝ => s • p) p 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const p
  have a : HasFDerivAt Y (fderiv ℝ Y p) ((1:ℝ) • p) := by rw [one_smul]; exact h.first
  exact (a.comp_hasDerivAt 1 c).unique
    ((hasDerivAt_const (1:ℝ) (Y p)).congr_of_eventuallyEq h.radial)

theorem MapGerm.rotate (h : MapGerm Y p) (k : MapGerm Z p) {ξ b : ℂ}
    (agree : ∀ᶠ q in 𝓝 p, Y q = ξ * Z q + b) (v : Point) :
    fderiv ℝ Y p v = ξ * fderiv ℝ Z p v := by
  have alt : HasFDerivAt Y (ξ • fderiv ℝ Z p) p :=
    ((k.first.const_mul ξ).add_const b).congr_of_eventuallyEq agree
  rw [h.first.unique alt]
  rfl

def orientation (Y : Development) (p x y : Point) : Prop :=
  0 < (star (fderiv ℝ Y p x) * fderiv ℝ Y p y).im

def MapGerm.jet (h : MapGerm Y p) {x y : Point} (o : orientation Y p x y) : PolarJet where
  a := fderiv ℝ Y p x
  b := fderiv ℝ Y p y
  ax := fderiv ℝ (fderiv ℝ Y) p x x
  ay := fderiv ℝ (fderiv ℝ Y) p y x
  bx := fderiv ℝ (fderiv ℝ Y) p x y
  byy := fderiv ℝ (fderiv ℝ Y) p y y
  pos := o
  torsion := h.smooth.isSymmSndFDerivAt (by simp) x y

end Thomson.DyadicGeo

