module

public import AtlasGlobeOverlap
public import AtlasPlanarPacking

@[expose] public section

/-!
# Exact translations for all matched labels and paths

The translated chart agrees on the entire radius-three ball, including
a margin beyond the closed parallelogram. All formulas use the same
choice of translation on both the site and its moving point.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Planar Real

variable {m n : ℕ} {y : Center} {v : Index} {M : ℝ} (g : Mesh m n)

theorem node_sup_norm (v : Index) : ‖node v‖ ≤ nodeRadius v := by
  rw [nodeRadius,quad_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor <;> apply le_sqrt_of_sq_le <;> rw [sq_abs] <;>
    linarith only [sq_nonneg (node v).1,sq_nonneg (node v).2]

theorem local_node (bound : Good M) (mem : y ∈ g.samples M)
    (deep : 2*M ≤ g.cuts.d y) (rad : nodeRadius v ≤ g.cuts.d y/131072) :
    g.sphere y (node v) ∈ g.samples M := by
  have high := g.deep_at bound mem.2
  have le := (node_sup_norm v).trans rad
  have fit : g.Fits y (node v) := le.trans (by linarith only [deep,bound.2])
  constructor
  · obtain ⟨i,e⟩ := g.sample_label high mem.1 fit
    exact ⟨v+i,by rw [node_add,e]⟩
  · have close := g.scaled_dist high fit
    rw [dist_comm] at close
    linarith only [close,le,g.cuts.lip y (g.sphere y (node v)),deep,bound.2]

theorem node_translate (bound : Good M) (mem : y ∈ g.samples M)
    (rad : nodeRadius v ≤ g.cuts.d y/131072) (x : Grid) (hx : ‖x‖ ≤ 3) :
    g.sphere (g.sphere y (node v)) x = g.sphere y (node v + x) := by
  have high := g.deep_at bound mem.2
  have le := (node_sup_norm v).trans rad
  have fit : g.Fits y (node v) := le.trans (by linarith only [mem.2,bound.2])
  have fit' : g.Fits y (node v+x) := (norm_add_le _ _).trans
    (by linarith only [le,hx,mem.2,bound.2])
  let z := g.sphere y (node v)
  have pointEq : point z = g.inverse y (node v) := g.sphere_point high fit
  have orientation : select z = select y := g.sphere_select high fit
  have near : dist (point z) (point y) ≤ g.depth y/128 := by
    rw [pointEq]; exact g.inverse_near high fit
  have proj : project y (point z) = z := by rw [pointEq]; rfl
  obtain ⟨b,agree⟩ := g.local_translation high near
  rw [proj] at agree
  have base := (agree _ near).2.2
  let q := g.inverse y (node v+x)
  obtain ⟨_,inside,move⟩ := agree q (g.inverse_near high fit')
  have shift : g.shift z x = (g.patch z).forward q := by
    have a : (g.patch y).forward (point z) = g.label y + g.h • node v :=
      g.forward_sphere high fit
    have d : (g.patch y).forward q = g.label y + g.h • (node v+x) :=
      ((g.patch y).backward_spec (g.target high fit')).2
    change (g.patch z).forward (point z)+g.h • x = _
    rw [base,a,move,d,smul_add]
    abel
  change project z ((g.patch z).backward (g.shift z x)) = project y q
  rw [shift,((g.patch z).forward_spec inside).2,project,orientation]
  rfl

end Thomson.Competitor.Cylinder.Globe.Mesh
