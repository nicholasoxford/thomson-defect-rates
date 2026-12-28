module

public import AtlasPaths
public import AtlasCurvePerturb

@[expose] public section

/-!
# Comparing a pair of chart paths with their affine approximations

The signed interaction uses symmetric samples on the first path and
a first difference on the second. A pointwise perturbation bound for
the mixed derivative therefore gives an inverse-cube error estimate.
-/
noncomputable section
namespace Thomson.Competitor
open Set

def pathDifference (p q : ℝ → Point) : ℝ :=
  (‖p 1 - q 1‖⁻¹ + ‖p (-1) - q 1‖⁻¹ - 2*‖p 0 - q 1‖⁻¹) -
  (‖p 1 - q 0‖⁻¹ + ‖p (-1) - q 0‖⁻¹ - 2*‖p 0 - q 0‖⁻¹)

theorem PathData.compare_lines {p q : ℝ → Point} {R L P Q : ℝ} {u v w : Point}
    (a : PathData p L P) (b : PathData q L Q)
    (hR : 0 < R) (hL : 1 ≤ L) (hP : 0 ≤ P) (hPR : P*R ≤ 1)
    (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ L)
    (distances : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      R/2 ≤ ‖p x - q y‖ ∧ ‖p x - q y‖ ≤ L*R)
    (lines : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      R/2 ≤ ‖x • v - (u + y • w)‖ ∧ ‖x • v - (u + y • w)‖ ≤ L*R)
    (du : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      ‖(p x - q y) - (x • v - (u + y • w))‖ ≤ L*P*R^2)
    (dv : ∀ x ∈ Icc (-1:ℝ) 1, ‖a.v x - v‖ ≤ L*P*R)
    (dw : ∀ y ∈ Icc (0:ℝ) 1, ‖b.v y - w‖ ≤ L*P*R) :
    |pathDifference p q - pathDifference (fun x => x • v) (fun y => u + y • w)| ≤
      2 * (100000 * (16*L^2)^4 * P * (R^3)⁻¹) := by
  have sub : Icc (0:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc_left (by norm_num)
  have sep : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, p x - q y ≠ 0 :=
    fun x hx y hy => norm_pos_iff.mp ((half_pos hR).trans_le (distances x hx y hy).1)
  let X := fun x : ℝ => x • v
  let Y := fun y : ℝ => u + y • w
  have sep' : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, X x - Y y ≠ 0 :=
    fun x hx y hy => norm_pos_iff.mp ((half_pos hR).trans_le (lines x hx y hy).1)
  have dX (x : ℝ) (_ : x ∈ Icc (-1:ℝ) 1) : HasDerivAt X v x := by
    simpa only [one_smul] using (hasDerivAt_id' x).smul_const v
  have dY (y : ℝ) (_ : y ∈ Icc (0:ℝ) 1) : HasDerivAt Y w y := by
    simpa only [one_smul] using ((hasDerivAt_id' y).smul_const w).const_add u
  unfold pathDifference
  rw [← CoulombJet.curves_difference a.dp a.dv (fun t ht => b.dp t (sub ht)) sep,
    ← CoulombJet.curves_difference (X' := fun _ => v) (X'' := fun _ => 0)
      (Y' := fun _ => w) dX (fun x _ => hasDerivAt_const x v) dY sep']
  apply CoulombJet.difference_sub_bound
  intro x hx y hy
  rw [CoulombJet.curves_mixed, CoulombJet.curves_mixed]
  obtain ⟨lo,hi⟩ := distances x hx y hy
  obtain ⟨lo',hi'⟩ := lines x hx y hy
  exact curve_mixed_kernel_perturb hR hL hP hPR lo hi lo' hi'
    (a.speed x hx) (b.speed y (sub hy)) hv hw (du x hx y hy) (dv x hx) (dw y hy)
    (a.accel x hx)

end Thomson.Competitor
