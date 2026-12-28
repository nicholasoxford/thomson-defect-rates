module

public import AtlasCompareLines
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Recovering comparison on an entire cell from tangency

The center error and the two integrated velocity errors each consume
at most one third of the allowed error in relative position.
-/
noncomputable section
namespace Thomson.Competitor
open Set

def Tangency (p q : ℝ → Point) (u v w : Point) (R L P : ℝ) : Prop :=
  ‖(p 0 - q 0) + u‖ ≤ (L/3)*P*R^2 ∧
  (∀ x ∈ Icc (-1:ℝ) 1, ‖deriv p x - v‖ ≤ (L/3)*P*R) ∧
  (∀ y ∈ Icc (0:ℝ) 1, ‖deriv q y - w‖ ≤ (L/3)*P*R)

variable {p q : ℝ → Point} {R L P Q : ℝ} {u v w : Point}

private theorem PathData.tangent_error (a : PathData p L P) {c M x : ℝ}
    (hc : c ≤ 0) (sub : Icc c 1 ⊆ Icc (-1:ℝ) 1)
    (dv : ∀ t ∈ Icc c 1, ‖deriv p t - v‖ ≤ M) (hx : x ∈ Icc c 1) :
    ‖(p x - x • v) - p 0‖ ≤ M := by
  have hz : (0:ℝ) ∈ Icc c 1 := ⟨hc,zero_le_one⟩
  have d (t : ℝ) (ht : t ∈ Icc c 1) :
      HasDerivAt (fun s : ℝ => p s - s • v) (deriv p t - v) t := by
    have line : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
    exact (a.dp t (sub ht)).differentiableAt.hasDerivAt.sub line
  have b := (convex_Icc c (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => deriv p t - v) (fun t ht => (d t ht).hasDerivWithinAt) dv hz hx
  rw [zero_smul,sub_zero,sub_zero,Real.norm_eq_abs] at b
  exact b.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (dv 0 hz)) (abs_le.mpr (sub hx)))

theorem Tangency.position (t : Tangency p q u v w R L P) (a : PathData p L P)
    (b : PathData q L Q) (hR : 1 ≤ R)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    ‖(p x - q y) - (x • v - (u + y • w))‖ ≤ L*P*R^2 := by
  have xb := a.tangent_error (by norm_num : (-1:ℝ) ≤ 0) (Subset.refl _) t.2.1 hx
  have yb := b.tangent_error le_rfl (Icc_subset_Icc_left (by norm_num)) t.2.2 hy
  have big : (L/3)*P*R ≤ (L/3)*P*R^2 := by
    exact (le_mul_of_one_le_right ((norm_nonneg _).trans xb) hR).trans_eq (by ring)
  have e : (p x - q y) - (x • v - (u + y • w)) =
      ((p 0 - q 0) + u) + ((p x - x • v) - p 0) - ((q y - y • w) - q 0) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add t.1 (xb.trans big))) (yb.trans big)).trans_eq ?_)
  ring

private theorem reference_length (hu : 2*R/3 ≤ ‖u‖ ∧ ‖u‖ ≤ 3*R/2)
    (hv : ‖v‖ ≤ L/2) (hw : ‖w‖ ≤ L/2) {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    2*R/3 - L ≤ ‖x • v - (u + y • w)‖ ∧ ‖x • v - (u + y • w)‖ ≤ 3*R/2 + L := by
  have xb : ‖x • v‖ ≤ L/2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hx)).trans hv
  have yb : ‖y • w‖ ≤ L/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy.2).trans hw
  have e := abs_norm_sub_norm_le (u + (y • w - x • v)) u
  rw [add_sub_cancel_left] at e
  have err := abs_le.mp (e.trans ((norm_sub_le _ _).trans (add_le_add yb xb)))
  rw [norm_sub_rev, add_sub_assoc]
  constructor
  · linarith only [err.1,hu.1]
  · linarith only [err.2,hu.2]

theorem PathData.compare_tangent (a : PathData p L P) (b : PathData q L Q)
    (hL : 2 ≤ L) (far : 12*L ≤ R) (hP : 0 ≤ P) (small : L*P*R ≤ 1/12)
    (hu : 2*R/3 ≤ ‖u‖ ∧ ‖u‖ ≤ 3*R/2) (hv : ‖v‖ ≤ L/2) (hw : ‖w‖ ≤ L/2)
    (t : Tangency p q u v w R L P) :
    |pathDifference p q - pathDifference (fun x => x • v) (fun y => u + y • w)| ≤
      2 * (100000 * (16*L^2)^4 * P * (R^3)⁻¹) := by
  have hR : 1 ≤ R := by linarith only [hL,far]
  have pos := zero_lt_one.trans_le hR
  have big : 1 ≤ L := by linarith only [hL]
  have pr : P*R ≤ 1 := by
    linarith only [small,mul_le_mul_of_nonneg_right big (mul_nonneg hP pos.le)]
  have two := mul_le_mul_of_nonneg_right hL pos.le
  have du := t.position a b hR
  have scale : (L/3)*P*R ≤ L*P*R := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hL]) hP) pos.le
  refine a.compare_lines b pos big hP pr (by linarith only [hv,hL])
    (by linarith only [hw,hL]) ?_ ?_ du ?_ ?_
  · intro x hx y hy
    have ref := reference_length hu hv hw hx hy
    have err := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (du x hx y hy))
    have small' := mul_le_mul_of_nonneg_right small pos.le
    constructor
    · linarith only [far,ref.1,err.1,small']
    · linarith only [far,ref.2,err.2,small',two,pos]
  · intro x hx y hy
    have ref := reference_length hu hv hw hx hy
    constructor
    · linarith only [far,ref.1,pos]
    · linarith only [far,ref.2,two,pos]
  · intro x hx
    rw [← (a.dp x hx).deriv]
    exact (t.2.1 x hx).trans scale
  · intro y hy
    have sub : Icc (0:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc_left (by norm_num)
    rw [← (b.dp y (sub hy)).deriv]
    exact (t.2.2 y hy).trans scale

end Thomson.Competitor
