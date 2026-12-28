module

public import AtlasLeafLevel

@[expose] public section

/-!
# All retained disks at one dyadic level

The same level supplies every leaf chart. Clearance needs only the
offset h·4^k at a level k seam, even for a smaller starting square.
At the two endpoints and the internal tips the offset is zero.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.DyadicLevel
open Real Blend Planar DyadicSquare

variable {A : DyadicLevel} {i j : A.Node} {v : Bool} {t ℓ : ℝ} {p z : Grid}

theorem width_formula (e : A.Adj i j v) :
    (incoming e).w = A.h*(4:ℝ)^(fork e).stem.length/A.root.side^2 := by
  change A.h/(ancestor e).side^2 = _
  rw [ancestor_size,div_pow,div_div_eq_mul_div,←pow_mul,mul_comm (fork e).stem.length,
    pow_mul,show (2:ℝ)^2 = 4 by norm_num]

theorem width_offset (e : A.Adj i j v) :
    A.h*(4:ℝ)^(fork e).stem.length ≤ (incoming e).w := by
  have pos := A.root.pos
  have small : A.root.side ≤ 1 := by
    linarith only [A.regular.rotation,abs_nonneg A.root.angle]
  rw [width_formula,le_div_iff₀ (by positivity)]
  have one : A.root.side^2 ≤ 1 := (pow_le_pow_left₀ pos.le small 2).trans_eq (one_pow _)
  exact mul_le_of_le_one_right (mul_nonneg A.pos.le (by positivity)) one

theorem tip_count (e : A.Adj i j v) :
    ((incoming e).d.count:ℝ) ≤ A.s/(A.h*(4:ℝ)^(fork e).stem.length) := by
  have hh := A.pos
  have ps : 0 < A.s := by rw [←A.tile_size i]; exact (A.tile i).pos
  exact ((incoming e).d.count_bound (incoming e).b.width).trans
    (div_le_div_of_nonneg_left ps.le (by positivity) (width_offset e))

/-- Clear of all interior seams, both terminal pieces and tips, in
coordinates of the original grid. -/
structure Clear (A : DyadicLevel) (p : Grid) (ℓ : ℝ) : Prop where
  seam : ∀ {i j : A.Node} {v : Bool} (e : A.Adj i j v),
    ∀ t, 0 ≤ t → t ≤ A.s →
      ℓ ≤ A.h*4^(fork e).stem.length + 4*dist p ((incoming e).c.point t)
  tips : ∀ {i j : A.Node} {v : Bool} (e : A.Adj i j v),
    ∀ k < (incoming e).d.count-1,
      ℓ ≤ 4*dist p ((incoming e).c.point ((incoming e).d.finish k))
  ends : ∀ {i j : A.Node} {v : Bool} (e : A.Adj i j v), (incoming e).EndClear p ℓ

namespace Clear

theorem edge (clear : A.Clear p ℓ) (e : A.Adj i j v) :
    (incoming e).Clear p ℓ :=
  ⟨fun t lo hi => (clear.seam e t lo hi).trans (add_le_add_left (width_offset e) _),
    clear.tips e⟩

theorem chart (clear : A.Clear p ℓ) (j : A.Node) :
    (A.chart j).Clear p ℓ := by
  intro v a eq
  by_cases ex : ∃ i, A.Adj i j v
  · obtain ⟨i,e⟩ := ex
    rw [present e] at eq
    rw [←Option.some.inj eq]
    exact clear.edge e
  · rw [absent ex] at eq
    contradiction

/-- The same pair of assembled leaf charts and a single element of
the lattice work simultaneously on the entire disk. -/
theorem transition (clear : A.Clear p ℓ) (deep : 10*A.γ ≤ ℓ)
    (e : A.Adj i j v) (lo : 0 ≤ t) (hi : t ≤ A.s)
    (hit : dist p ((incoming e).c.point t) ≤ ℓ/128) :
    ∃ k : Index, ∀ z : Grid, dist z p ≤ ℓ/128 →
      z ∈ (A.chart i).patch.source ∧ z ∈ (A.chart j).patch.source ∧
      (A.chart j).patch.forward z = (A.chart i).patch.forward z + A.h • node k :=
  (incoming e).period_disk (present e) (A.chart i) deep (clear.edge e)
    (clear.ends e) lo hi hit

theorem derivatives (clear : A.Clear p ℓ) (deep : 10*A.γ ≤ ℓ)
    (cap : ℓ ≤ √A.h) (center : p ∈ (A.tile i).box) (close : dist z p ≤ ℓ/128) :
    let F := A.chart i
    let q := F.patch.fromGrid z
    z ∈ F.patch.source ∧
    ‖iteratedFDeriv ℝ 1 F.potential.H q‖ ≤ edgeCost*A.h ∧
    ‖iteratedFDeriv ℝ 2 F.potential.H q‖ ≤ 8*edgeCost*A.h/ℓ ∧
    ‖iteratedFDeriv ℝ 3 F.potential.H q‖ ≤ 64*edgeCost*A.h/ℓ^2 := by
  have small : ℓ ≤ A.s := by linarith only [cap,A.ends,sqrt_nonneg A.h,show A.L = 2*√A.h from rfl]
  have pos : 0 < ℓ := by linarith only [deep,A.regularizer]
  have box : z ∈ (A.chart i).patch.source := by
    have bound := close
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at bound
    apply (A.chart i).contains
    · exact (abs_sub_le _ p.1 _).trans
        (by linarith only [bound.1,center.1,A.tile_size i,small,pos])
    · exact (abs_sub_le _ p.2 _).trans
        (by linarith only [bound.2,center.2,A.tile_size i,small,pos])
  exact ⟨box,(A.chart i).disk_derivatives deep (clear.chart i) box close⟩

end Clear
end Thomson.Competitor.Cylinder.DyadicLevel
