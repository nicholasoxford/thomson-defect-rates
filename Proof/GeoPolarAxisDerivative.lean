module

public import GeoPolarPath
public import GeoFrameAxes
public import GeoMaps

@[expose] public section

/-!
# Differentiating a tensor entry along a rotation

The four moving-axis factors and the three independent stretch coefficients
all contribute to the result. The row divergence can subsequently be taken
using the purely algebraic connection identity.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical RoundCenter

def PolarJet.entry (a b : ℂ) (x y u v : ℝ) :=
  Axes.form ((left a b).re-1) (left a b).im ((right a b).im-1) x y u v

theorem PolarJet.Path.entry_derivative {j : PolarJet} {a b : ℝ → ℂ}
    {f : Axes} {i k : Fin 3} (h : j.Path a b (f.y k) (f.x k))
    {x y : Fin 3 → ℝ → ℝ} (hx : ∀ l, x l 0 = f.x l) (hy : ∀ l, y l 0 = f.y l)
    (dx : ∀ l, HasDerivAt (x l) (-f.z l * f.y k) 0)
    (dy : ∀ l, HasDerivAt (y l) (f.z l * f.x k) 0) :
    HasDerivAt (fun r => entry (a r) (b r) (x i r) (y i r) (x k r) (y k r))
      (j.change f i k) 0 := by
  have l := (h.ds11.mul (dx i)).mul (dx k)
  have m := h.ds12.mul (((dx i).mul (dy k)).add ((dy i).mul (dx k)))
  have n := (h.ds22.mul (dy i)).mul (dy k)
  apply ((l.add m).add n).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,hx,hy,h.a0,h.b0,change,Axes.change,Axes.eval,
    Axes.form,s11,s12,s22,left,right,U]
  ring

namespace Frame
variable {p : Center} {x y : Point} {Y : Development} {X V : ℝ → Point}

def column (Y : Development) (p : Center) (b : Fin 3) (X : ℝ → Point) (r : ℝ) :=
  fderiv ℝ Y (spin b r p.val) (X r)

private theorem parallel_column {p : Point} {u : ℝ → Point}
    {A : Point → Point →L[ℝ] ℂ} {B : Point →L[ℝ] Point →L[ℝ] ℂ}
    {s t c : ℝ} (eq : u 0 = p)
    (d : HasFDerivAt A B p) (tan : A p p = 0)
    (du : HasDerivAt u (s • x - t • y) 0) (dx : HasDerivAt X (c • p) 0) :
    HasDerivAt (fun r => A (u r) (X r))
      ((s:ℂ)*B x (X 0) - (t:ℂ)*B y (X 0)) 0 := by
  subst p
  simpa only [Function.comp_apply,map_sub,map_smul,sub_apply,smul_apply,tan,smul_zero,
    add_zero,Complex.real_smul] using (d.comp_hasDerivAt 0 du).clm_apply dx

theorem column_deriv (g : MapGerm Y p.val) (h : TangentBasis p x y) (sign : ℝ)
    (b : Fin 3) {c : ℝ} (dx : HasDerivAt X (c • p.val) 0) :
    HasDerivAt (column Y p b X)
      (((h.axes sign).y b:ℂ)*fderiv ℝ (fderiv ℝ Y) p.val x (X 0) -
        ((h.axes sign).x b:ℂ)*fderiv ℝ (fderiv ℝ Y) p.val y (X 0)) 0 := by
  have du := (spin_hasDeriv b p.val).congr_deriv (h.generator_eq sign b)
  exact parallel_column (u := fun r => spin b r p.val) (spin_zero_vec b p.val)
    g.second g.tangent du dx

theorem column_path (g : MapGerm Y p.val) (h : TangentBasis p x y)
    (o : orientation Y p.val x y) (sign : ℝ) (b : Fin 3) (e : X 0 = x) (e' : V 0 = y)
    (dx : HasDerivAt X (-(h.axes sign).y b • p.val) 0)
    (dv : HasDerivAt V ((h.axes sign).x b • p.val) 0) :
    (g.jet o).Path (column Y p b X) (column Y p b V) ((h.axes sign).y b) ((h.axes sign).x b) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [column,spin_zero_vec,e]; rfl
  · rw [column,spin_zero_vec,e']; rfl
  · have d := column_deriv g h sign b dx
    rw [e] at d
    exact d
  · have d := column_deriv g h sign b dv
    rw [e'] at d
    exact d

end Frame
end Thomson.DyadicGeo
