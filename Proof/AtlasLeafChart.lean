module

public import AtlasInlet

@[expose] public section

/-!
# Perturbing both incoming edges of a leaf

Each of the two slots is either empty or carries a fixed choice of
periods. The closed collars are disjoint. Locally the sum is always
one of the summands, so there is no extra factor in any derivative
bound, including at the edges of the supports.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Blend Filter Topology

variable {Q : DyadicSquare} {hq : Q.Regular} {s L h γ : ℝ}

structure LeafChart (Q : DyadicSquare) (hq : Q.Regular) (s L h γ : ℝ) where
  size : Q.side = s
  tiny : s ≤ 1/2000000
  pos : 0 < h
  endPos : 0 < L
  regPos : 0 < γ
  budget : 16*edgeCost*h ≤ γ
  side : (v : Bool) → Option (Inlet Q hq s L h γ v)

namespace LeafChart
variable (F : LeafChart Q hq s L h γ) {p : Grid} {v : Bool}

def term (v : Bool) : Grid → ℝ := (F.side v).elim (fun _ => 0) Inlet.H

theorem term_smooth (v : Bool) : ContDiff ℝ 3 (F.term v) := by
  unfold term
  cases F.side v with
  | none => exact contDiff_const
  | some a => exact a.smooth F.regPos

theorem term_off (off : ¬band Q s L v (unmixed hq p)) :
    F.term v =ᶠ[𝓝 p] fun _ => 0 := by
  unfold term
  cases F.side v with
  | none => exact EventuallyEq.rfl
  | some a => exact a.zero_off off

theorem term_control (v : Bool) (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000) :
    TwoScale (F.term v) p edgeCost h L γ := by
  unfold term
  cases F.side v with
  | none =>
    exact TwoScale.zero_near contDiff_const EventuallyEq.rfl edgeCost_pos.le
      F.pos.le F.endPos.le F.regPos
  | some a => exact a.uniform F.regPos hu hy

def H : Grid → ℝ := F.term false + F.term true

theorem smooth : ContDiff ℝ 3 F.H := (F.term_smooth false).add (F.term_smooth true)

theorem isolate (off : ¬band Q s L (!v) (unmixed hq p)) :
    F.H =ᶠ[𝓝 p] F.term v := by
  filter_upwards [F.term_off off] with q zero
  cases v <;> simp only [Bool.not_true,Bool.not_false] at zero <;>
    simp only [H,Pi.add_apply,zero,add_zero,zero_add]

theorem isolate_some {a : Inlet Q hq s L h γ v}
    (present : F.side v = some a) (off : ¬band Q s L (!v) (unmixed hq p)) :
    F.H =ᶠ[𝓝 p] a.H := by
  have e : F.term v = a.H := by rw [term,present]; rfl
  exact e ▸ F.isolate off

theorem zero_off (off : ∀ v : Bool, ¬band Q s L v (unmixed hq p)) :
    F.H =ᶠ[𝓝 p] fun _ => 0 :=
  (F.isolate (v := false) (off _)).trans (F.term_off (off _))

theorem uniform (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000) :
    TwoScale F.H p edgeCost h L γ := by
  by_cases atWest : band Q s L true (unmixed hq p)
  · exact (F.term_control true hu hy).transfer F.smooth
      (F.isolate (band_excludes F.endPos atWest))
  · exact (F.term_control false hu hy).transfer F.smooth (F.isolate atWest)

theorem support {p : Grid} (active : F.H p ≠ 0) :
    |hq.jet.longitude Q.x p.1 p.2 - Q.x| ≤ s ∧ |p.2| ≤ s := by
  have aux (v : Bool) (nz : F.term v p ≠ 0) :
      |hq.jet.longitude Q.x p.1 p.2 - Q.x| ≤ s ∧ |p.2| ≤ s := by
    unfold term at nz
    cases hv : F.side v with
    | none => rw [hv] at nz; exact False.elim (nz rfl)
    | some a =>
      rw [hv] at nz
      exact a.c.physical_support a.d (H := a.b.H) (γ := γ) hq F.size a.b.width F.endPos nz
  by_cases a : F.term false p = 0
  · rw [H,Pi.add_apply,a,zero_add] at active
    exact aux true active
  · exact aux false a

def potential : Potential (1/10000) :=
  Potential.ofGrid F.H F.smooth (by norm_num)
    (fun u Y hu hy => (F.uniform (p := (u,Y)) hu hy).small F.regPos
      (by linarith only [F.budget,F.regPos]))
    Q.x hq.range le_rfl (by linarith only [F.tiny])
    (fun _ _ _ _ active => F.support active)

def patch : MixedBox := F.potential.patch Q.x hq.range le_rfl

theorem gradient (p : Grid) (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000) :
    |F.potential.correction.X p.1 p.2| ≤ edgeCost*h ∧
    |F.potential.correction.V p.1 p.2| ≤ edgeCost*h :=
  ⟨(F.potential.gradient p).1.trans ((F.uniform hu hy).gradient F.regPos),
    (F.potential.gradient p).2.trans ((F.uniform hu hy).gradient F.regPos)⟩

theorem unshift {z : Grid} (inside : z ∈ F.patch.source) :
    dist (unmixed hq (F.patch.fromGrid z)) z ≤ edgeCost*h := by
  let p := F.patch.fromGrid z
  obtain ⟨box,grid⟩ := F.patch.fromGrid_spec inside
  have X : (unmixed hq p).1 + F.potential.correction.X p.1 p.2 = z.1 := congrArg Prod.fst grid
  have Y : p.2+hq.jet.z = z.2 := congrArg Prod.snd grid
  change (unmixed hq p).2 = z.2 at Y
  change dist (unmixed hq p) z ≤ _
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,←X,Y,sub_self,abs_zero,sub_add_cancel_left,abs_neg]
  exact max_le (F.gradient p box.1.le box.2.le).1 (mul_pos edgeCost_pos F.pos).le

theorem contains {z : Grid} (hx : |z.1-Q.x| ≤ 3*s) (hy : |z.2-Q.y| ≤ 3*s) :
    z ∈ F.patch.source :=
  F.potential.correction.source_inner Q.x hq.range F.potential.pos le_rfl
    (by linarith only [hx,F.tiny])
    (by change |z.2-Q.y| ≤ _; linarith only [hy,F.tiny])

end LeafChart
end Thomson.Competitor.Cylinder
