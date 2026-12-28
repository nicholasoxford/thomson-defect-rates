module

public import AtlasGlobeLattice

@[expose] public section

/-!
# Selecting sites and the exact inverse identity inside a cell

A center is retained when its label is a scaled lattice node and the
common cut depth is above the fixed guard threshold. The depth threshold
does not depend on the population or the refinement level.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Globe.Mesh
open Planar Real Set MeasureTheory Blend
attribute [local instance] sphereMeas sphereBorel

variable {m n : ℕ} {y z : Center} {u v : Grid} {M : ℝ} (g : Mesh m n)

def site (g : Mesh m n) (y : Center) : Prop := ∃ i : Index, g.label y = g.h • node i

def Good (M : ℝ) : Prop := 10*CommonSide.edgeFactor ≤ M ∧ 1000000 ≤ M

def samples (M : ℝ) : Set Center := {y | g.site y ∧ M ≤ g.cuts.d y}
def cell (y : Center) : Set Center := g.sphere y '' tile

theorem deep_at (bound : Good M) (high : M ≤ g.cuts.d y) : g.Deep y := bound.1.trans high
theorem room_at (bound : Good M) (high : M ≤ g.cuts.d y) : 131072 ≤ g.cuts.d y :=
  (by norm_num : (131072:ℝ) ≤ 1000000).trans (bound.2.trans high)

theorem sphere_point (deep : g.Deep y) (fit : g.Fits y u) :
    point (g.sphere y u) = g.inverse y u :=
  (g.local_owner deep (g.inverse_near deep fit)).2.2.1

theorem sphere_select (deep : g.Deep y) (fit : g.Fits y u) :
    select (g.sphere y u) = select y :=
  g.select_stable deep.positive (g.local_owner deep (g.inverse_near deep fit)).2.2.2.2

theorem sphere_zero (deep : g.Deep y) : g.sphere y 0 = y := by
  have e : (g.patch y).backward (g.label y) = point y :=
    ((g.patch y).forward_spec (g.center_source deep)).2
  rw [sphere,inverse,shift,smul_zero,add_zero,e,project_point]

theorem scaled_dist (deep : g.Deep y) (fit : g.Fits y u) :
    radius n*dist (g.sphere y u) y ≤ 1792*‖u‖ := by
  obtain ⟨_,_,eq,_⟩ := g.local_owner deep (g.inverse_near deep fit)
  have x : |(g.inverse y u).2| ≤ 19/20 := by
    rw [←eq]
    exact (point_height _).trans (by norm_num)
  have step := chart_chord (pole (select y)) x
    ((point_height y).trans (by norm_num : (3:ℝ)/4 ≤ 19/20))
  rw [point_eq] at step
  refine (mul_le_mul_of_nonneg_left
    (step.trans (mul_le_mul_of_nonneg_left (g.inverse_dist deep fit) (by norm_num)))
    (radius_pos g.size).le).trans_eq ?_
  linarith only [congrArg (fun t : ℝ => t*‖u‖) g.scale]

theorem cell_dist (deep : g.Deep y) (room : 131072 ≤ g.cuts.d y)
    (mem : z ∈ g.cell y) : radius n*dist z y ≤ 3584 := by
  obtain ⟨u,hu,rfl⟩ := mem
  exact (g.scaled_dist deep (g.tile_fit room hu)).trans (by linarith only [tile_norm hu])

theorem sphere_injective (deep : g.Deep y) (fu : g.Fits y u) (fv : g.Fits y v)
    (eq : g.sphere y u = g.sphere y v) : u = v :=
  g.inverse_inj deep fu fv ((g.sphere_point deep fu).symm.trans
    ((congrArg point eq).trans (g.sphere_point deep fv)))

theorem forward_sphere (deep : g.Deep y) (fit : g.Fits y u) :
    (g.patch y).forward (point (g.sphere y u)) = g.label y + g.h • u := by
  rw [g.sphere_point deep fit]
  exact ((g.patch y).backward_spec (g.target deep fit)).2

theorem reverse (deep : g.Deep y) (fit : g.Fits y u) :
    g.sphere (g.sphere y u) (-u) = y := by
  let z := g.sphere y u
  have eq : point z = g.inverse y u := g.sphere_point deep fit
  have frame : select z = select y := g.sphere_select deep fit
  have near : dist (point z) (point y) ≤ g.depth y/128 := by
    rw [eq]; exact g.inverse_near deep fit
  have proj : project y (point z) = z := by rw [eq]; rfl
  obtain ⟨b,agree⟩ := g.local_translation deep near
  rw [proj] at agree
  have self : dist (point y) (point y) ≤ g.depth y/128 :=
    by rw [dist_self]; exact div_nonneg deep.positive.le (by norm_num)
  obtain ⟨_,inside,a⟩ := agree _ self
  have c := (agree _ near).2.2
  have value : (g.patch y).forward (point z) = g.label y + g.h • u :=
    g.forward_sphere deep fit
  have off : g.shift z (-u) = (g.patch z).forward (point y) := by
    change (g.patch z).forward (point z) + g.h • (-u) = _
    rw [c,value,smul_neg,a]
    change g.label y + g.h • u + g.h • node b + -(g.h • u) = g.label y + g.h • node b
    abel
  change project z ((g.patch z).backward (g.shift z (-u))) = _
  rw [off,((g.patch z).forward_spec inside).2,project,frame,point_eq]

theorem cover (bound : Good M) (high : M+3584 < g.cuts.d y) :
    ∃ z ∈ g.samples M, y ∈ g.cell z := by
  have large : M ≤ g.cuts.d y := by linarith only [high]
  have deep := g.deep_at bound large
  obtain ⟨i,u,hu,lattice⟩ := lattice_scaled g.pos (g.label y)
  have fit : g.Fits y (-u) := by
    unfold Fits
    rw [norm_neg]
    exact g.tile_fit (g.room_at bound large) hu
  let z := g.sphere y (-u)
  refine ⟨z,⟨?_,?_⟩,u,hu,?_⟩
  · obtain ⟨j,eq⟩ := g.inverse_label deep fit
    exact ⟨i+j,by rw [node_add,smul_add,eq,shift,lattice]⟩
  · have close : radius n*dist z y ≤ 3584 :=
      (g.scaled_dist deep fit).trans (by rw [norm_neg]; linarith only [tile_norm hu])
    rw [dist_comm] at close
    linarith only [close,g.cuts.lip y z,high]
  · have rev := g.reverse deep fit
    rw [neg_neg] at rev
    exact rev

end Thomson.Competitor.Cylinder.Globe.Mesh
