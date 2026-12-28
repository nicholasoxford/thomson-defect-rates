module

public import AtlasLeafClearance

@[expose] public section

/-!
# Uniform depth estimates for the sum of incoming corrections

No terminal margin is needed for these estimates. A positive depth
bounded by all offset seams and all interior tips controls the common
derivative scale on the entire small grid disk, including the tapers.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Blend Filter Topology

variable {Q : DyadicSquare} {hq : Q.Regular} {s L h γ ℓ : ℝ} {v : Bool}
    {p z q : Grid}

theorem CommonSide.distance_bound {P : DyadicSquare} (c : CommonSide P Q s)
    {t r : ℝ} (along : |(c.coords hq.jet Q.x q).1-t| ≤ r)
    (normal : |(c.coords hq.jet Q.x q).2| ≤ r) :
    dist (unmixed hq q) (c.point t) ≤ r := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  exact (c.coords_iff hq.jet Q.x t r q).mp ⟨along,normal⟩

namespace Inlet
variable (a : Inlet Q hq s L h γ v)

theorem depth_control (hg : 0 < γ) (pos : 0 < ℓ) (clear : a.Clear p ℓ)
    (hu : |q.1| ≤ 1/10000) (hy : |q.2| ≤ 1/10000)
    (near : dist (unmixed hq q) p ≤ ℓ/64) :
    TwoScale a.H q edgeCost h L (ℓ/8) := by
  let V := a.c.coords hq.jet Q.x
  have hL := a.b.width.trans_le a.large
  have hr : 0 < ℓ/8 := by positivity
  by_cases active : |(V q).2| ≤ a.w/4 ∧ L ≤ (V q).1 ∧ (V q).1 ≤ s-L
  · have lo := hL.le.trans active.2.1
    have hi := active.2.2.trans (sub_le_self _ hL.le)
    have reverse := near
    rw [dist_comm] at reverse
    have width : ℓ/8 ≤ a.w := by
      have d : dist (unmixed hq q) (a.c.point (V q).1) ≤ a.w/4 :=
        a.c.distance_bound (by change |(V q).1-(V q).1| ≤ _; rw [sub_self,abs_zero]
                               exact (div_pos a.b.width (by norm_num)).le) active.1
      linarith only [clear.seam _ lo hi,dist_triangle p (unmixed hq q) (a.c.point (V q).1),
        reverse,d,pos]
    have tip (j : ℕ) (hj : j < a.d.count-1) :
        ℓ/8 ≤ tipRadius (a.d.finish j) γ (V q) := by
      let t := a.d.finish j
      have d : dist (unmixed hq q) (a.c.point t) ≤ tipRadius t γ (V q) := by
        simp only [tipRadius,Prod.norm_def,Real.norm_eq_abs]
        apply a.c.distance_bound
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
      change ℓ/8 ≤ tipRadius t γ (V q)
      have cut : ℓ ≤ 4*dist p (a.c.point t) := clear.tips j hj
      linarith only [cut,dist_triangle p (unmixed hq q) (a.c.point t),reverse,d,pos]
    exact (a.b.estimates a.large hg a.gs hu hy hr width tip).resize a.b.pos.le hr le_rfl
      (mul_le_mul_of_nonneg_left a.large edgeCost_pos.le)
  · exact TwoScale.zero_near (a.smooth hg)
      (edge_off a.d (a.c.coords_smooth _ _).continuous a.b.width hL active)
      edgeCost_pos.le a.b.pos.le hL.le hr

end Inlet

namespace LeafChart
variable (F : LeafChart Q hq s L h γ)

def Clear (p : Grid) (ℓ : ℝ) : Prop :=
  ∀ (v : Bool) (a : Inlet Q hq s L h γ v), F.side v = some a → a.Clear p ℓ

theorem term_depth (v : Bool) (pos : 0 < ℓ) (clear : F.Clear p ℓ)
    (hu : |q.1| ≤ 1/10000) (hy : |q.2| ≤ 1/10000)
    (near : dist (unmixed hq q) p ≤ ℓ/64) :
    TwoScale (F.term v) q edgeCost h L (ℓ/8) := by
  unfold term
  cases hv : F.side v with
  | none =>
    exact TwoScale.zero_near contDiff_const EventuallyEq.rfl edgeCost_pos.le
      F.pos.le F.endPos.le (by positivity)
  | some a => exact a.depth_control F.regPos pos (clear v a hv) hu hy near

theorem depth_control (pos : 0 < ℓ) (clear : F.Clear p ℓ)
    (hu : |q.1| ≤ 1/10000) (hy : |q.2| ≤ 1/10000)
    (near : dist (unmixed hq q) p ≤ ℓ/64) :
    TwoScale F.H q edgeCost h L (ℓ/8) := by
  by_cases active : band Q s L true (unmixed hq q)
  · exact (F.term_depth true pos clear hu hy near).transfer F.smooth
      (F.isolate (band_excludes F.endPos active))
  · exact (F.term_depth false pos clear hu hy near).transfer F.smooth (F.isolate active)

theorem disk_scale (deep : 10*γ ≤ ℓ) (clear : F.Clear p ℓ)
    (inside : z ∈ F.patch.source) (close : dist z p ≤ ℓ/128) :
    TwoScale F.H (F.patch.fromGrid z) edgeCost h L (ℓ/8) := by
  have pos : 0 < ℓ := by linarith only [deep,F.regPos]
  have box := (F.patch.fromGrid_spec inside).1
  exact F.depth_control pos clear box.1.le box.2.le
    ((dist_triangle _ z p).trans (by linarith only [F.unshift inside,close,deep,F.budget,pos]))

theorem disk_derivatives (deep : 10*γ ≤ ℓ) (clear : F.Clear p ℓ)
    (inside : z ∈ F.patch.source) (close : dist z p ≤ ℓ/128) :
    let q := F.patch.fromGrid z
    ‖iteratedFDeriv ℝ 1 F.potential.H q‖ ≤ edgeCost*h ∧
    ‖iteratedFDeriv ℝ 2 F.potential.H q‖ ≤ 8*edgeCost*h/ℓ ∧
    ‖iteratedFDeriv ℝ 3 F.potential.H q‖ ≤ 64*edgeCost*h/ℓ^2 := by
  have pos : 0 < ℓ/8 := by linarith only [deep,F.regPos]
  have e := F.disk_scale deep clear inside close
  exact ⟨e.gradient pos,(e.hessian pos).trans_eq (by ring),(e.third pos).trans_eq (by ring)⟩

end LeafChart
end Thomson.Competitor.Cylinder
