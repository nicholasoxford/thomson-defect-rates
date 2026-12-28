module

public import GeoPolarBounds
public import GeoConnection

@[expose] public section

/-!
# Estimates in the three rotation axes

Row divergence cancels the derivatives of the axes, so no additional
assumptions on the normal coefficients are needed in the quantitative
bound. A scalar weight is allowed to vary on the scale of the patch.
-/
noncomputable section
namespace Thomson.DyadicGeo
open PolarJet

private theorem part_unit {x : Fin 3 → ℝ} (eq : ∑ i, (x i)^2 = 1) (k : Fin 3) :
    |x k| ≤ 1 := by
  have h : (x k)^2 ≤ 1 := (Finset.single_le_sum
    (f := fun i => (x i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq eq
  simpa using sq_le_sq.mp (h.trans_eq (one_pow 2).symm)

theorem Axes.x_bound (f : Axes) (i : Fin 3) : |f.x i| ≤ 1 := part_unit f.xx i
theorem Axes.y_bound (f : Axes) (i : Fin 3) : |f.y i| ≤ 1 := part_unit f.yy i

namespace PolarJet.Controlled

variable {j : PolarJet} {r B : ℝ} (h : j.Controlled r B) (f : Axes)

private theorem product {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u*v| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv

private theorem weighted {u v : ℝ} (hv : |v| ≤ 1) : |u*v| ≤ |u| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hv

include h in
theorem tensor_bound (i k : Fin 3) : |j.tensor f (i,k)| ≤ 6*B := by
  obtain ⟨a,b,c⟩ := h.stretch
  have first := (weighted (u := j.s11) (product (f.x_bound i) (f.x_bound k))).trans a
  have last := (weighted (u := j.s22) (product (f.y_bound i) (f.y_bound k))).trans c
  have middle : |j.s12 * (f.x i*f.y k + f.y i*f.x k)| ≤ 2*B := by
    rw [abs_mul,mul_comm (2:ℝ)]
    apply mul_le_mul b _ (abs_nonneg _) ((abs_nonneg _).trans b)
    apply (abs_add_le _ _).trans
    linarith only [product (f.x_bound i) (f.y_bound k),product (f.y_bound i) (f.x_bound k)]
  change |Axes.form j.s11 j.s12 j.s22 (f.x i) (f.y i) (f.x k) (f.y k)| ≤ _
  rw [Axes.form,mul_assoc,mul_assoc j.s22]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) last).trans
  linarith only [first,middle]

include h in
theorem omega_bound (hr : 0 ≤ r) (i : Fin 3) : r*|j.omega f i| ≤ 24*B := by
  rw [omega]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (weighted (f.x_bound i)) (weighted (f.y_bound i))) hr).trans
  linarith only [h.angular]

include h in
theorem row_bound (hr : 0 ≤ r) (i : Fin 3) : r*|∑ k, j.change f i k| ≤ 120*B := by
  obtain ⟨ax,bx,ay,byy⟩ := h.variation
  simp only [change]
  rw [f.divergence]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (weighted (f.x_bound i)) (weighted (f.y_bound i))) hr).trans
  have a := (abs_sub _ _).trans (add_le_add (Complex.abs_re_le_norm j.bx')
    (Complex.abs_re_le_norm j.ay'))
  have b := (abs_sub _ _).trans (add_le_add (Complex.abs_im_le_norm j.bx')
    (Complex.abs_im_le_norm j.ay'))
  linarith only [bx,ay,mul_le_mul_of_nonneg_left (add_le_add a b) hr]

include h in
theorem weighted_row_bound (hr : 0 ≤ r) (i : Fin 3) {v K : ℝ} (hv : |v| ≤ 1)
    {dv : Fin 3 → ℝ} (hd : ∀ k, r*|dv k| ≤ K) :
    r*|∑ k, (dv k * j.tensor f (i,k) + v * j.change f i k)| ≤ (18*K+120)*B := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr).trans
  rw [mul_add]
  have a : r*|∑ k, dv k * j.tensor f (i,k)| ≤ 18*K*B := by
    have term (k) : r*|dv k * j.tensor f (i,k)| ≤ K*(6*B) := by
      rw [abs_mul,← mul_assoc]
      exact mul_le_mul (hd k) (h.tensor_bound f i k) (abs_nonneg _)
        ((mul_nonneg hr (abs_nonneg _)).trans (hd k))
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr).trans
    rw [Finset.mul_sum,Fin.sum_univ_three]
    linarith only [term 0,term 1,term 2]
  rw [mul_comm v]
  apply (add_le_add a (mul_le_mul_of_nonneg_left (weighted hv) hr)).trans
  linarith only [h.row_bound f hr i]

end PolarJet.Controlled
end Thomson.DyadicGeo
