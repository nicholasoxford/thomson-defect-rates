module

public import GeoSpinRecover

@[expose] public section

/-!
# Regularity and size of the recovered velocity

These estimates apply also in the transition layer of the base cutoff,
where the scaled stretch need not be the actual metric stretch of a map.
-/
noncomputable section
namespace Thomson.DyadicGeo
open Spherical Spherical.Zonal RoundCenter

variable {M : Fin 3 × Fin 3 → ℝ} {w : Fin 3 → ℝ}

theorem spinDenom_bound (small : ∀ a, |M a| ≤ 1/10) : 1/2 ≤ spinDenom M := by
  have tr : -(3/10) ≤ ∑ i, M (i,i) := by
    rw [Fin.sum_univ_three]
    linarith only [(abs_le.mp (small (0,0))).1,(abs_le.mp (small (1,1))).1,
      (abs_le.mp (small (2,2))).1]
  have piece (i k : Fin 3) : M (i,k)*M (k,i) ≤ 1/10 * (1/10) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (small _) (small _) (abs_nonneg _) (by norm_num)
  have row (i : Fin 3) : (∑ k, M (i,k)*M (k,i)) ≤ 3/100 := by
    rw [Fin.sum_univ_three]
    linarith only [piece i 0,piece i 1,piece i 2]
  have total : (∑ i, ∑ k, M (i,k)*M (k,i)) ≤ 9/100 := by
    rw [Fin.sum_univ_three]
    linarith only [row 0,row 1,row 2]
  unfold spinDenom
  linarith only [tr,total,sq_nonneg (∑ i, M (i,i))]

theorem recoverSpin_bound {r B : ℝ} (hr : 0 ≤ r) (small : ∀ a, |M a| ≤ 1/10)
    (bound : ∀ i, r * |w i| ≤ B) (i : Fin 3) : r * |recoverSpin M w i| ≤ 4*B := by
  have den := spinDenom_bound small
  have pos : 0 < spinDenom M := by linarith only [den]
  have nn := (mul_nonneg hr (abs_nonneg _)).trans (bound i)
  have piece (k : Fin 3) : r*|M (i,k)*w k| ≤ 1/10*B := by
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul (small _) (bound k) (mul_nonneg hr (abs_nonneg _)) (by norm_num)
  rw [recoverSpin,abs_div,abs_of_pos pos,← mul_div_assoc,div_le_iff₀ pos]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)) hr).trans
  rw [Fin.sum_univ_three]
  linarith only [nn,bound i,piece 0,piece 1,piece 2,mul_le_mul_of_nonneg_left den nn]

private theorem constant_c1 (a : ℝ) : SpinC1 (fun _ => a) :=
  SpinC1.of_derivative continuous_const (fun _ _ => 0) (fun _ => continuous_const)
    (fun _ _ => hasDerivAt_const 0 a)

theorem SpinC1.div_nonzero {u v : Center → ℝ} (h : SpinC1 u) (k : SpinC1 v)
    (nz : ∀ p, v p ≠ 0) : SpinC1 (fun p => u p / v p) := by
  refine SpinC1.of_derivative (h.cont.div k.cont nz)
    (fun i p => (rotD i u p * v p - u p * rotD i v p) / (v p)^2)
    (fun i => (((h.cont_rotD i).mul k.cont).sub (h.cont.mul (k.cont_rotD i))).div
      (k.cont.pow 2) fun p => pow_ne_zero 2 (nz p)) ?_
  intro i p
  apply ((h.deriv i p).div (k.deriv i p) (nz _)).congr_deriv
  simp only [spin_zero]

variable {A : Center → Fin 3 × Fin 3 → ℝ} {V : Center → Fin 3 → ℝ}

theorem spinDenom_smooth (ha : ∀ a, SpinC1 (fun p => A p a)) :
    SpinC1 (fun p => spinDenom (A p)) := by
  have tr : SpinC1 (fun p => ∑ i, A p (i,i)) :=
    SpinC1.sum (F := fun i p => A p (i,i)) fun i _ => ha (i,i)
  have tr2 : SpinC1 (fun p => ∑ i, ∑ k, A p (i,k)*A p (k,i)) := by
    refine SpinC1.sum (F := fun i p => ∑ k, A p (i,k)*A p (k,i)) fun i _ => ?_
    exact SpinC1.sum (F := fun k p => A p (i,k)*A p (k,i)) fun k _ =>
      (ha _).mul (ha _)
  simp only [spinDenom,pow_two]
  exact ((constant_c1 1).add tr).add (((tr.mul tr).sub tr2).div_nonzero (constant_c1 2)
    (fun _ => by norm_num))

theorem recoverSpin_smooth (ha : ∀ a, SpinC1 (fun p => A p a))
    (hv : ∀ i, SpinC1 (fun p => V p i)) (small : ∀ p a, |A p a| ≤ 1/10) (i : Fin 3) :
    SpinC1 (fun p => recoverSpin (A p) (V p) i) := by
  have nz (p : Center) : spinDenom (A p) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (spinDenom_bound (small p))).ne'
  exact ((hv i).add (SpinC1.sum (F := fun k p => A p (i,k)*V p k) fun k _ =>
    (ha _).mul (hv _))).div_nonzero (spinDenom_smooth ha) nz

end Thomson.DyadicGeo
