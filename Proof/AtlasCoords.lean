module

public import AtlasCutoff
public import AtlasPolynomialNorm

@[expose] public section

/-!
# Derivatives of the unmodified edge coordinates

The first component is tangential, and the second is signed normal.
Changing between the two orientations swaps coordinates, an isometry
in the product norm. Translation by the origin or a tip and addition
of a constant third coordinate do not affect any positive-order bound.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open scoped ContDiff

namespace Blend

structure CoordBounds (V : Grid → Grid) (p : Grid) (D : ℝ) : Prop where
  smooth : ContDiff ℝ 3 V
  tangent : coord_bound D (fun z => (V z).1) p
  normal : coord_bound D (fun z => (V z).2) p

namespace CoordBounds

variable {V : Grid → Grid} {p : Grid} {D : ℝ} (c : CoordBounds V p D)

include c in
theorem grid_bound (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i V p‖ ≤ D^i := by
  have e := iteratedFDeriv_prodMk (c.smooth.fst.contDiffAt (x := p))
    c.smooth.snd.contDiffAt (by exact_mod_cast hi : (i : ℕ∞ω) ≤ 3)
  change iteratedFDeriv ℝ i V p = _ at e
  rw [e,ContinuousMultilinearMap.opNorm_prod]
  exact max_le (c.tangent i lo hi) (c.normal i lo hi)

include c in
theorem tip_smooth (a γ : ℝ) :
    ContDiff ℝ 3 (fun z => ((V z).1-a,(V z).2,γ)) :=
  (c.smooth.fst.sub contDiff_const).prodMk (c.smooth.snd.prodMk contDiff_const)

private theorem pair_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Grid → E} {g : Grid → F} {i : ℕ} {T : ℝ}
    (hf : ContDiffAt ℝ i f p) (hg : ContDiffAt ℝ i g p)
    (u : ‖iteratedFDeriv ℝ i f p‖ ≤ T) (v : ‖iteratedFDeriv ℝ i g p‖ ≤ T) :
    ‖iteratedFDeriv ℝ i (fun z => (f z,g z)) p‖ ≤ T := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl,ContinuousMultilinearMap.opNorm_prod]
  exact max_le u v

include c in
theorem tip_bound (a γ : ℝ) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun z => ((V z).1-a,(V z).2,γ)) p‖ ≤ D^i := by
  have h : ContDiffAt ℝ i V p := c.smooth.contDiffAt.of_le (by exact_mod_cast hi)
  let f : Grid → ℝ := fun z => (V z).1
  have ax : ContDiffAt ℝ i (f - fun _ => a) p := h.fst.sub contDiffAt_const
  have tx : ‖iteratedFDeriv ℝ i (f - fun _ => a) p‖ ≤ D^i := by
    have hf : ContDiffAt ℝ i f p := h.fst
    rw [iteratedFDeriv_sub_apply hf contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp lo),Pi.zero_apply,sub_zero]
    exact c.tangent i lo hi
  have cg : ContDiffAt ℝ i (fun _ : Grid => γ) p := contDiffAt_const
  have tg : ‖iteratedFDeriv ℝ i (fun _ : Grid => γ) p‖ ≤ D^i := by
    rw [iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp lo),Pi.zero_apply,norm_zero]
    exact (norm_nonneg _).trans (c.normal i lo hi)
  exact pair_bound ax (h.snd.prodMk cg) tx (pair_bound h.snd cg (c.normal i lo hi) tg)

end CoordBounds
end Blend

namespace Jet
open Blend

/-- The horizontal coordinate origin x₂ is the leaf's center longitude.
The vector o is the start of the physical edge. -/
def edgeCoords (j : Jet) (x₂ : ℝ) (o : Grid) (vertical : Bool) (p : Grid) : Grid :=
  if vertical then (p.2+j.z-o.2,j.longitude x₂ p.1 p.2-o.1)
  else (j.longitude x₂ p.1 p.2-o.1,p.2+j.z-o.2)

theorem edge_smooth (j : Jet) (x₂ : ℝ) (o : Grid) (vertical : Bool) :
    ContDiff ℝ 3 (j.edgeCoords x₂ o vertical) := by
  have h₁ : ContDiff ℝ 3 (fun p : Grid => j.longitude x₂ p.1 p.2-o.1) := by
    unfold longitude
    fun_prop
  have h₂ : ContDiff ℝ 3 (fun p : Grid => p.2+j.z-o.2) := by fun_prop
  cases vertical
  · exact h₁.prodMk h₂
  · exact h₂.prodMk h₁

private theorem alt_bound (z y₀ : ℝ) (p : Grid) :
    coord_bound 40 (fun t => t.2+z-y₀) p := by
  have a : Partials (fun t => t.2+z-y₀) (fun _ => 0) (fun _ => 1) := by
    refine ⟨by fun_prop,?_⟩
    intro x y s t u _ hy
    simpa only [zero_mul,zero_add,one_mul] using (hy.add_const z).sub_const y₀
  intro i lo hi
  interval_cases i
  · exact (a.first contDiff_const contDiff_const p).trans (by norm_num)
  · have e := a.norm_bound (k := 1) contDiff_const contDiff_const p
    exact e.trans (by norm_num [iteratedFDeriv_const_of_ne])
  · have e := a.norm_bound (k := 2) contDiff_const contDiff_const p
    exact e.trans (by norm_num [iteratedFDeriv_const_of_ne])

variable {j : Jet} {p : Grid}

private theorem long_bound (h : j.Range) (x₂ x₀ : ℝ)
    (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000) :
    coord_bound 40 (fun z => j.longitude x₂ z.1 z.2 - x₀) p := by
  let a : Grid → ℝ := fun z => j.A z.1 z.2
  let b : Grid → ℝ := fun z => j.C z.1 z.2
  have da (k : ℕ) : ContDiff ℝ k a := by unfold a A Jet.da; fun_prop
  have db (k : ℕ) : ContDiff ℝ k b := by unfold b C dc; fun_prop
  have m : Partials (fun z => j.longitude x₂ z.1 z.2 - x₀) a b := by
    refine ⟨by unfold longitude; fun_prop,?_⟩
    intro x y s t u hx hy
    exact (j.longitude_deriv x₂ hx hy).sub_const x₀
  have ma : Partials a (fun _ => j.m) (fun _ => j.n) := by
    refine ⟨(da 1).differentiable (by simp),?_⟩
    intro x y s t u hx hy
    exact ((hx.const_mul j.m).add (hy.const_mul j.n)).const_add j.a
  have mb : Partials b (fun _ => j.n) (fun _ => j.o) := by
    refine ⟨(db 1).differentiable (by simp),?_⟩
    intro x y s t u hx hy
    exact ((hx.const_mul j.n).add (hy.const_mul j.o)).const_add j.c
  intro i lo hi
  interval_cases i
  · obtain ⟨_,_,ha,_,hb⟩ := h.mixed_box hu hy
    refine (m.first (da 0) (db 0) p).trans ?_
    exact (add_le_add ha hb).trans (by norm_num)
  · obtain ⟨_,hm,hn,ho⟩ := h.third_bounds
    refine (m.norm_bound (da 1) (db 1) p).trans
      ((add_le_add (ma.first contDiff_const contDiff_const p)
        (mb.first contDiff_const contDiff_const p)).trans ?_)
    exact (add_le_add (add_le_add hm hn) (add_le_add hn ho)).trans (by norm_num)
  · refine (m.norm_bound (da 2) (db 2) p).trans
      ((add_le_add (ma.norm_bound (k := 1) contDiff_const contDiff_const p)
        (mb.norm_bound (k := 1) contDiff_const contDiff_const p)).trans ?_)
    norm_num [iteratedFDeriv_const_of_ne]

theorem Range.edge_bounds (h : j.Range) (x₂ : ℝ) (o : Grid) (vertical : Bool)
    (hu : |p.1| ≤ 1/10000) (hy : |p.2| ≤ 1/10000) :
    CoordBounds (j.edgeCoords x₂ o vertical) p 40 := by
  have x := long_bound h x₂ o.1 hu hy
  have y := alt_bound j.z o.2 p
  cases vertical
  · exact ⟨j.edge_smooth _ _ _,x,y⟩
  · exact ⟨j.edge_smooth _ _ _,y,x⟩

end Jet

namespace Segment
variable {h : ℝ} (e : Segment h)

theorem edgeCoords_eq (o : Grid) (vertical : Bool) (p : Grid) :
    e.k.edgeCoords e.x₂ o vertical p =
      if vertical then (p.2+e.k.z-o.2,e.gridX p.1 (p.2+e.k.z)-o.1)
      else (e.gridX p.1 (p.2+e.k.z)-o.1,p.2+e.k.z-o.2) := by
  simp only [Jet.edgeCoords, gridX,add_sub_cancel_right]

end Segment
end Thomson.Competitor.Cylinder

