module

public import AtlasPolynomial

@[expose] public section

/-! # Uniform bounds at each order up to three in the mixed plane -/
noncomputable section
namespace Thomson.Competitor.Cylinder

theorem Partials.first {f a b : Grid → ℝ} (h : Partials f a b)
    (ha : ContDiff ℝ 0 a) (hb : ContDiff ℝ 0 b) (x : Grid) :
    ‖iteratedFDeriv ℝ 1 f x‖ ≤ |a x| + |b x| := by
  have t := h.norm_bound (k := 0) (by simpa using ha) (by simpa using hb) x
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using t

namespace Chord
open Planar
variable {e : Chord} {σ : Vec} {z p : Grid} {κ h W D : ℝ}

theorem StripBound.first (q : e.StripBound σ κ h W D)
    (hx : |p.1-z.1| ≤ 100*W) (hy : |p.2-z.2| ≤ 100*W) :
    ‖iteratedFDeriv ℝ 1 (e.polynomial σ z κ) p‖ ≤ 2*gradientCost D*h := by
  have s := (e.polynomial_partials σ z κ).norm_bound
    (e.polU_smooth σ z 0) (e.polY_smooth σ z 0) p
  rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero,Real.norm_eq_abs,Real.norm_eq_abs] at s
  obtain ⟨a,b⟩ := q.gradient _ _ hx hy
  exact s.trans ((add_le_add a b).trans_eq (by ring))

theorem StripBound.second (q : e.StripBound σ κ h W D) (w : 0 < W)
    (hx : |p.1-z.1| ≤ 100*W) (hy : |p.2-z.2| ≤ 100*W) :
    ‖iteratedFDeriv ℝ 2 (e.polynomial σ z κ) p‖ * W ≤ 4*hessianCost D*h := by
  have g := (e.polynomial_partials σ z κ).norm_bound
    (e.polU_smooth σ z 1) (e.polY_smooth σ z 1) p
  have a := (e.polU_partials σ z).norm_bound (e.polB_smooth σ z 0) (e.polA_smooth σ z 0) p
  have b := (e.polY_partials σ z).norm_bound (e.polA_smooth σ z 0) (e.polC_smooth σ z 0) p
  have t := mul_le_mul_of_nonneg_right (g.trans (add_le_add a b)) w.le
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,polB,polA,polC] at t
  obtain ⟨u,v,f⟩ := q.hessian _ _ hx hy
  linarith only [u,v,f,t]


theorem Conditions.third_norm (q : e.Conditions h) (σ : Vec) (z : Grid) (κ : ℝ) (p : Grid) :
    ‖iteratedFDeriv ℝ 3 (e.polynomial σ z κ) p‖ ≤ 4800 := by
  have g := (e.polynomial_partials σ z κ).norm_bound
    (e.polU_smooth σ z 2) (e.polY_smooth σ z 2) p
  have a := (e.polU_partials σ z).norm_bound (e.polB_smooth σ z 1) (e.polA_smooth σ z 1) p
  have b := (e.polY_partials σ z).norm_bound (e.polA_smooth σ z 1) (e.polC_smooth σ z 1) p
  have m := (e.polA_partials σ z).first contDiff_const contDiff_const p
  have n := (e.polB_partials σ z).first contDiff_const contDiff_const p
  have o := (e.polC_partials σ z).first contDiff_const contDiff_const p
  obtain ⟨hl,hm,hn,ho⟩ := q.first.third_bounds
  obtain ⟨jl,jm,jn,jo⟩ := q.second.third_bounds
  have d {u v : ℝ} (hu : |u| ≤ 300) (hv : |v| ≤ 300) : |u-v| ≤ 600 :=
    (abs_sub _ _).trans ((add_le_add hu hv).trans (by norm_num))
  refine (g.trans (add_le_add a b)).trans
    ((add_le_add (add_le_add n m) (add_le_add m o)).trans ?_)
  linarith only [d hl jl,d hm jm,d hn jn,d ho jo]

end Chord
end Thomson.Competitor.Cylinder

