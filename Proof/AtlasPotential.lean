module

public import AtlasBoxDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

/-!
# From one smooth scalar perturbation to the two inverse equations

The inputs are the potential, a uniform Hessian bound on the closed
mixed square, and vanishing on its boundary. Only tangential derivatives
are needed on the sides, so the endpoints are covered by one-sided
uniqueness and the support hypothesis needs no exterior enlargement.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Set
open scoped ContDiff

structure Potential (r : ℝ) where
  H : ℝ × ℝ → ℝ
  pos : 0 < r
  smooth : ContDiff ℝ 3 H
  small : ∀ u Y, |u| ≤ r → |Y| ≤ r → ‖iteratedFDeriv ℝ 2 H (u,Y)‖ ≤ 1/4
  sideX : ∀ u Y, |u| = r → |Y| ≤ r → H (u,Y) = 0
  sideV : ∀ u Y, |u| ≤ r → |Y| = r → H (u,Y) = 0

namespace Potential

variable {r s : ℝ} {j : Jet}

/-- The support is measured using the *unmodified* grid. The condition
only concerns points of the closed mixed square. -/
def ofGrid (H : ℝ × ℝ → ℝ) (sm : ContDiff ℝ 3 H) (hr : 0 < r)
    (small : ∀ u Y, |u| ≤ r → |Y| ≤ r → ‖iteratedFDeriv ℝ 2 H (u,Y)‖ ≤ 1/4)
    (x₀ : ℝ) (h : j.Range) (hs : r ≤ 1/10000) (narrow : 14*s < r)
    (supp : ∀ u Y, |u| ≤ r → |Y| ≤ r → H (u,Y) ≠ 0 →
      |j.longitude x₀ u Y - x₀| ≤ s ∧ |Y| ≤ s) : Potential r := by
  have bd := h.endpoints (X := fun u Y => H (u,Y)) (V := fun u Y => H (u,Y))
    (x₀ := x₀) hs narrow (fun u Y hu hy active => supp u Y hu hy (active.elim id id))
  exact ⟨H,hr,sm,small,bd.1,bd.2⟩

variable (P : Potential r)

def ex : ℝ × ℝ := (1,0)
def ey : ℝ × ℝ := (0,1)

theorem ex_norm : ‖ex‖ = 1 := by simp [ex,Prod.norm_def]
theorem ey_norm : ‖ey‖ = 1 := by simp [ey,Prod.norm_def]

def d (v p : ℝ × ℝ) : ℝ := fderiv ℝ P.H p v

def dd (v w p : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ P.H) p v w

theorem smooth_d (v : ℝ × ℝ) : ContDiff ℝ 2 (P.d v) :=
  (P.smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

theorem smooth_dd (v w : ℝ × ℝ) : ContDiff ℝ 1 (P.dd v w) :=
  (((P.smooth.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).clm_apply contDiff_const).clm_apply contDiff_const

theorem symmetric (p v w : ℝ × ℝ) : P.dd v w p = P.dd w v p :=
  (P.smooth.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num) v w

theorem der {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (df : HasDerivAt f v t) : HasDerivAt (fun z => P.H (f z)) (P.d v (f t)) t :=
  ((P.smooth.differentiable (by norm_num)) (f t)).hasFDerivAt.comp_hasDerivAt t df

theorem der_d {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (w : ℝ × ℝ)
    (df : HasDerivAt f v t) :
    HasDerivAt (fun z => P.d w (f z)) (P.dd v w (f t)) t := by
  have sm := P.smooth.fderiv_right (m := 2) (by norm_num)
  have di := ((sm.differentiable (by norm_num)) (f t)).hasFDerivAt.comp_hasDerivAt t df
  exact (di.clm_apply (hasDerivAt_const t w)).congr_deriv (by simp [dd])

variable {v w : ℝ × ℝ}

theorem d_bound (p : ℝ × ℝ) (hv : ‖v‖ = 1) :
    |P.d v p| ≤ ‖iteratedFDeriv ℝ 1 P.H p‖ := by
  rw [norm_iteratedFDeriv_one,← Real.norm_eq_abs]
  exact ((fderiv ℝ P.H p).le_opNorm v).trans_eq (by rw [hv,mul_one])

theorem dd_bound (p : ℝ × ℝ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |P.dd v w p| ≤ ‖iteratedFDeriv ℝ 2 P.H p‖ := by
  let T := fderiv ℝ (fderiv ℝ P.H) p
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,← Real.norm_eq_abs]
  refine ((T v).le_opNorm w).trans ?_
  rw [hw,mul_one]
  exact (T.le_opNorm v).trans_eq (by rw [hv,mul_one])

theorem third_bound (p : ℝ × ℝ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖fderiv ℝ (P.dd v w) p‖ ≤ ‖iteratedFDeriv ℝ 3 P.H p‖ := by
  have sm := (P.smooth.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)
  have one := norm_iteratedFDeriv_clm_apply_const (c := v) (sm.contDiffAt (x := p))
    (n := 1) (by norm_num)
  have two := norm_iteratedFDeriv_clm_apply_const (c := w)
    ((sm.clm_apply (contDiff_const (c := v))).contDiffAt (x := p)) (n := 1) (by norm_num)
  rw [hv,one_mul,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv] at one
  rw [hw,one_mul,norm_iteratedFDeriv_one] at two
  exact two.trans one

private theorem side_zero {a t : ℝ} {f : ℝ → ℝ} (hr : 0 < r)
    (ht : |t| ≤ r) (hf : HasDerivAt f a t) (zero : ∀ z, |z| ≤ r → f z = 0) : a = 0 := by
  have un := uniqueDiffOn_Icc (by linarith : -r < r) t (abs_le.mp ht)
  have flat : HasDerivWithinAt f 0 (Icc (-r) r) t :=
    (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr_of_mem
      (fun z hz => zero z (abs_le.mpr hz)) (abs_le.mp ht)
  exact un.eq_deriv _ hf.hasDerivWithinAt flat

def correction : Correction r where
  X u Y := P.d ey (u,Y)
  V u Y := P.d ex (u,Y)
  A u Y := P.dd ex ey (u,Y)
  B u Y := P.dd ex ex (u,Y)
  C u Y := P.dd ey ey (u,Y)
  derivs u Y _ _ := by
    have dx : HasDerivAt (fun t => (t,Y)) ex u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u Y)
    have dy : HasDerivAt (fun t => (u,t)) ey Y :=
      (hasDerivAt_const Y u).prodMk (hasDerivAt_id' Y)
    exact ⟨P.der_d ey dx,P.der_d ey dy,P.der_d ex dx,
      (P.der_d ex dy).congr_deriv (P.symmetric _ _ _)⟩
  small u Y hu hy := by
    have b := P.small u Y hu hy
    exact ⟨(P.dd_bound _ ex_norm ey_norm).trans b,(P.dd_bound _ ex_norm ex_norm).trans b,
      (P.dd_bound _ ey_norm ey_norm).trans b⟩
  endsX u Y hu hy := by
    have dy : HasDerivAt (fun t => (u,t)) ey Y :=
      (hasDerivAt_const Y u).prodMk (hasDerivAt_id' Y)
    exact side_zero P.pos hy (P.der dy) (fun t ht => P.sideX u t hu ht)
  endsV u Y hu hy := by
    have dx : HasDerivAt (fun t => (t,Y)) ex u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u Y)
    exact side_zero P.pos hu (P.der dx) (fun t ht => P.sideV t Y ht hy)

theorem gradient (p : ℝ × ℝ) :
    |P.correction.X p.1 p.2| ≤ ‖iteratedFDeriv ℝ 1 P.H p‖ ∧
    |P.correction.V p.1 p.2| ≤ ‖iteratedFDeriv ℝ 1 P.H p‖ :=
  ⟨P.d_bound p ey_norm,P.d_bound p ex_norm⟩

theorem hessian (p : ℝ × ℝ) :
    |P.correction.A p.1 p.2| ≤ ‖iteratedFDeriv ℝ 2 P.H p‖ ∧
    |P.correction.B p.1 p.2| ≤ ‖iteratedFDeriv ℝ 2 P.H p‖ ∧
    |P.correction.C p.1 p.2| ≤ ‖iteratedFDeriv ℝ 2 P.H p‖ :=
  ⟨P.dd_bound p ex_norm ey_norm,P.dd_bound p ex_norm ex_norm,P.dd_bound p ey_norm ey_norm⟩

theorem third (p : ℝ × ℝ) :
    ‖fderiv ℝ (fun q : ℝ × ℝ => P.correction.A q.1 q.2) p‖ ≤ ‖iteratedFDeriv ℝ 3 P.H p‖ ∧
    ‖fderiv ℝ (fun q : ℝ × ℝ => P.correction.B q.1 q.2) p‖ ≤ ‖iteratedFDeriv ℝ 3 P.H p‖ ∧
    ‖fderiv ℝ (fun q : ℝ × ℝ => P.correction.C q.1 q.2) p‖ ≤ ‖iteratedFDeriv ℝ 3 P.H p‖ :=
  ⟨P.third_bound p ex_norm ey_norm,P.third_bound p ex_norm ex_norm,P.third_bound p ey_norm ey_norm⟩

variable (x₀ : ℝ) (h : j.Range) (hs : r ≤ 1/10000)

def patch : MixedBox := P.correction.patch x₀ h P.pos hs

theorem mixed_differentiable (p : ℝ × ℝ) :
    DifferentiableAt ℝ (P.patch x₀ h hs).grid p ∧
    DifferentiableAt ℝ (P.patch x₀ h hs).label p :=
  P.correction.mixed_differentiable x₀ h P.pos hs
    ((P.smooth_d ey).differentiable (by norm_num) p)
    ((P.smooth_d ex).differentiable (by norm_num) p)

theorem forward_deriv {p : ℝ × ℝ} (hp : p ∈ (P.patch x₀ h hs).source) :
    let m := P.patch x₀ h hs
    let q := m.fromGrid p
    let A := P.correction.a j q
    let B := P.correction.b j q
    let C := P.correction.d j q
    HasFDerivAt m.forward (MixedBox.mat (1/A) (-C/A) (B/A) ((A^2-B*C)/A)) p :=
  P.correction.forward_deriv x₀ h P.pos hs hp (P.mixed_differentiable x₀ h hs _)

theorem backward_deriv {p : ℝ × ℝ} (hp : p ∈ (P.patch x₀ h hs).target) :
    let m := P.patch x₀ h hs
    let q := m.fromLabel p
    let A := P.correction.a j q
    let B := P.correction.b j q
    let C := P.correction.d j q
    HasFDerivAt m.backward (MixedBox.mat ((A^2-B*C)/A) (C/A) (-B/A) (1/A)) p :=
  P.correction.backward_deriv x₀ h P.pos hs hp (P.mixed_differentiable x₀ h hs _)

theorem backward_area {p : ℝ × ℝ} (hp : p ∈ (P.patch x₀ h hs).target) (v w : ℝ × ℝ) :
    let D := fderiv ℝ (P.patch x₀ h hs).backward p
    (D v).1 * (D w).2 - (D w).1 * (D v).2 = v.1*w.2 - v.2*w.1 :=
  P.correction.backward_area x₀ h P.pos hs hp (P.mixed_differentiable x₀ h hs _) v w

end Potential
end Thomson.Competitor.Cylinder

