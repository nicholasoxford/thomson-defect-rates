module

public import AtlasPartial
public import AtlasTaylorTips

@[expose] public section

/-! # Mixed-coordinate derivatives as continuous multilinear maps -/
noncomputable section
namespace Thomson.Competitor.Cylinder.Chord
open Planar
variable (e : Chord) (σ : Vec) (z : Grid) (κ : ℝ)

def polynomial (p : Grid) := e.glue σ (p.1-z.1) (p.2-z.2)+κ
def polU (p : Grid) := e.dU σ (p.1-z.1) (p.2-z.2)
def polY (p : Grid) := e.dY σ (p.1-z.1) (p.2-z.2)
def polA (p : Grid) := e.dA σ (p.1-z.1) (p.2-z.2)
def polB (p : Grid) := e.dB σ (p.1-z.1) (p.2-z.2)
def polC (p : Grid) := e.dC σ (p.1-z.1) (p.2-z.2)

theorem polynomial_smooth (k : ℕ) : ContDiff ℝ k (e.polynomial σ z κ) := by
  unfold polynomial glue Jet.shifted Jet.potential
  fun_prop

theorem polynomial_partials : Partials (e.polynomial σ z κ) (e.polU σ z) (e.polY σ z) := by
  refine ⟨(e.polynomial_smooth σ z κ 1).differentiable (by simp),?_⟩
  intro x y s t u hx hy
  exact (e.glue_deriv σ (hx.sub_const z.1) (hy.sub_const z.2)).add_const κ

theorem polU_smooth (k : ℕ) : ContDiff ℝ k (e.polU σ z) := by
  unfold polU dU Jet.ordinate
  fun_prop

theorem polU_partials : Partials (e.polU σ z) (e.polB σ z) (e.polA σ z) := by
  refine ⟨(e.polU_smooth σ z 1).differentiable (by simp),?_⟩
  intro x y s t u hx hy
  exact (e.dU_deriv σ (hx.sub_const z.1) (hy.sub_const z.2))

theorem polY_smooth (k : ℕ) : ContDiff ℝ k (e.polY σ z) := by
  unfold polY dY Jet.longitude
  fun_prop

theorem polY_partials : Partials (e.polY σ z) (e.polA σ z) (e.polC σ z) := by
  refine ⟨(e.polY_smooth σ z 1).differentiable (by simp),?_⟩
  intro x y s t u hx hy
  exact (e.dY_deriv σ (hx.sub_const z.1) (hy.sub_const z.2))

theorem polA_smooth (k : ℕ) : ContDiff ℝ k (e.polA σ z) := by
  unfold polA dA Jet.A Jet.da
  fun_prop

theorem polA_partials : Partials (e.polA σ z) (fun _ => e.first.m - e.second.m) (fun _ => e.first.n - e.second.n) := by
  refine ⟨(e.polA_smooth σ z 1).differentiable (by simp),?_⟩
  intro x y s t u hx hy
  exact (e.dA_deriv σ (hx.sub_const z.1) (hy.sub_const z.2))

theorem polB_smooth (k : ℕ) : ContDiff ℝ k (e.polB σ z) := by
  unfold polB dB Jet.B Jet.db
  fun_prop

theorem polB_partials : Partials (e.polB σ z) (fun _ => e.first.l - e.second.l) (fun _ => e.first.m - e.second.m) := by
  refine ⟨(e.polB_smooth σ z 1).differentiable (by simp),?_⟩
  intro x y s t u hx hy
  exact (e.dB_deriv σ (hx.sub_const z.1) (hy.sub_const z.2))

theorem polC_smooth (k : ℕ) : ContDiff ℝ k (e.polC σ z) := by
  unfold polC dC Jet.C Jet.dc
  fun_prop

theorem polC_partials : Partials (e.polC σ z) (fun _ => e.first.n - e.second.n) (fun _ => e.first.o - e.second.o) := by
  refine ⟨(e.polC_smooth σ z 1).differentiable (by simp),?_⟩
  intro x y s t u hx hy
  exact (e.dC_deriv σ (hx.sub_const z.1) (hy.sub_const z.2))

end Thomson.Competitor.Cylinder.Chord

