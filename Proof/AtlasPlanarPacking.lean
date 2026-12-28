module

public import CellLaw
public import CellTail
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Packing and inverse-power tails on the triangular lattice

An integer coordinate box bounds the number of nodes in a disk.
For a finite set of exterior nodes, remove the shell from its nearest
radius to twice that radius. The remainder has at least twice the
minimum radius. The finite estimate extends to arbitrary, possibly
infinite sets of exterior labels by nonnegativity.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real

def nodeRadius (i : Index) := √(quad Strain.zero (node i))

theorem nodeRadius_nonneg (i : Index) : 0 ≤ nodeRadius i := sqrt_nonneg _

theorem nodeRadius_sq (i : Index) :
    nodeRadius i ^ 2 = (2/√3)*Triangle.form i := by
  rw [nodeRadius,Real.sq_sqrt (quad_zero_nonneg _),node,quad_zero,Triangle.site_sq]

private theorem coordinate_box {r : ℝ} (hr : 1 ≤ r) {i : Index} (hi : nodeRadius i ≤ r) :
    |(i.1:ℝ)| ≤ 2*r ∧ |(i.2:ℝ)| ≤ 2*r := by
  have scale : 1 ≤ (2:ℝ)/√3 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have pos : 0 ≤ Triangle.form i :=
    (mul_nonneg_iff_of_pos_left (zero_lt_one.trans_le scale)).mp
      (by rw [← nodeRadius_sq]; exact sq_nonneg _)
  have form : Triangle.form i ≤ r^2 := by
    refine (le_mul_of_one_le_left pos scale).trans ?_
    rw [← nodeRadius_sq]
    exact pow_le_pow_left₀ (nodeRadius_nonneg i) hi _
  unfold Triangle.form at form
  have h : (i.1:ℝ)^2 + (i.2:ℝ)^2 ≤ 2*r^2 := by
    linarith only [form,sq_nonneg ((i.1:ℝ)+i.2)]
  have nn : 0 ≤ 2*r := by linarith only [hr]
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) nn).mp
    rw [sq_abs]
    linarith only [h,sq_nonneg (i.2:ℝ),sq_nonneg r]
  · apply (sq_le_sq₀ (abs_nonneg _) nn).mp
    rw [sq_abs]
    linarith only [h,sq_nonneg (i.1:ℝ),sq_nonneg r]

theorem planar_packing {r : ℝ} (hr : 1 ≤ r) {s : Finset Index}
    (near : ∀ i ∈ s, nodeRadius i ≤ r) : (s.card : ℝ) ≤ 25*r^2 := by
  let m : ℤ := ⌊2*r⌋
  let b : Finset ℤ := Finset.Icc (-m) m
  have mem (k : ℤ) (hk : |(k:ℝ)| ≤ 2*r) : k ∈ b := by
    have e := abs_le.mp hk
    apply Finset.mem_Icc.mpr
    constructor
    · have h : -k ≤ m := Int.le_floor.mpr (by rw [Int.cast_neg]; linarith only [e.1])
      omega
    · exact Int.le_floor.mpr e.2
  have sub : s ⊆ b ×ˢ b := by
    intro i hi
    obtain ⟨u,v⟩ := coordinate_box hr (near i hi)
    exact Finset.mem_product.mpr ⟨mem _ u,mem _ v⟩
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by linarith only [hr])
  have card : (b.card : ℝ) ≤ 5*r := by
    have e : (b.card : ℤ) = m + 1 - -m := Int.card_Icc_of_le (-m) m (by omega)
    have e' : (b.card : ℝ) = (m:ℝ) + 1 - -(m:ℝ) := by exact_mod_cast e
    have ub : (m:ℝ) ≤ 2*r := Int.floor_le _
    linarith only [hr,e',ub]
  have le : (s.card:ℝ) ≤ ((b ×ˢ b).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
  rw [Finset.card_product, Nat.cast_mul] at le
  exact le.trans ((mul_self_le_mul_self (by positivity) card).trans_eq (by ring))

theorem planar_packing_tail {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 1 ≤ r)
    {s : Finset Index} (far : ∀ i ∈ s, r ≤ nodeRadius i) :
    (∑ i ∈ s, (nodeRadius i ^ (m+2))⁻¹) ≤ 200/r^m := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,least⟩ := s.exists_min_image nodeRadius ne
      have lower : r ≤ nodeRadius i := far i hi
      have one : 1 ≤ nodeRadius i := hr.trans lower
      have pos : 0 < nodeRadius i := zero_lt_one.trans_le one
      have two : 1 ≤ 2*nodeRadius i := by linarith only [one]
      let a := s.filter fun j => nodeRadius j ≤ 2*nodeRadius i
      let b := s.filter fun j => ¬ nodeRadius j ≤ 2*nodeRadius i
      have card : (a.card : ℝ) ≤ 25*(2*nodeRadius i)^2 :=
        planar_packing two fun j hj => (Finset.mem_filter.mp hj).2
      have head : (∑ j ∈ a, (nodeRadius j ^ (m+2))⁻¹) ≤ 100/(nodeRadius i)^m := by
        calc
          _ ≤ ∑ _j ∈ a, (nodeRadius i ^ (m+2))⁻¹ := by
            refine Finset.sum_le_sum fun j hj => inv_anti₀ (by positivity) ?_
            exact pow_le_pow_left₀ pos.le (least j (Finset.mem_filter.mp hj).1) _
          _ = a.card * (nodeRadius i ^ (m+2))⁻¹ := by rw [Finset.sum_const,nsmul_eq_mul]
          _ ≤ 25*(2*nodeRadius i)^2 * (nodeRadius i ^ (m+2))⁻¹ :=
            mul_le_mul_of_nonneg_right card (by positivity)
          _ = _ := by rw [pow_add,mul_pow]; field_simp; ring
      have sub : b ⊂ s := Finset.filter_ssubset.mpr ⟨i,hi,not_not.mpr (by linarith only [pos])⟩
      have tail : (∑ j ∈ b, (nodeRadius j ^ (m+2))⁻¹) ≤ 100/(nodeRadius i)^m := by
        refine (ih b sub two
          (fun j hj => (not_le.mp (Finset.mem_filter.mp hj).2).le)).trans ?_
        have pow2 : (2:ℝ) ≤ 2^m := by
          simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
        rw [mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right pow2 (show 0 ≤ nodeRadius i ^ m by positivity)]
      rw [← Finset.sum_filter_add_sum_filter_not (s := s) (fun j => nodeRadius j ≤ 2*nodeRadius i)]
      refine (add_le_add head tail).trans ?_
      rw [← add_div,show (100:ℝ)+100=200 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (zero_lt_one.trans_le hr) _)
        (pow_le_pow_left₀ (zero_le_one.trans hr) lower _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
      exact div_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hr) _)

theorem planar_packing_tsum {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 1 ≤ r)
    {S : Set Index} (far : ∀ i ∈ S, r ≤ nodeRadius i) :
    Summable (fun i : S => (nodeRadius i.val ^ (m+2))⁻¹) ∧
    (∑' i : S, (nodeRadius i.val ^ (m+2))⁻¹) ≤ 200/r^m := by
  let f (i : S) := (nodeRadius i.val ^ (m+2))⁻¹
  have nn : 0 ≤ f := fun i => inv_nonneg.mpr (pow_nonneg (nodeRadius_nonneg i.val) _)
  have bd (s : Finset S) : ∑ i ∈ s, f i ≤ 200/r^m := by
    have h : ∀ i ∈ s.image Subtype.val, r ≤ nodeRadius i := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact far j.val j.property
    have est := planar_packing_tail hm hr h
    rw [Finset.sum_image Subtype.val_injective.injOn] at est
    exact est
  have hs := summable_of_sum_le nn bd
  exact ⟨hs,hs.tsum_le_of_sum_le bd⟩

theorem planar_fourth_tail {r : ℝ} (hr : 1 ≤ r) {S : Set Index}
    (far : ∀ i ∈ S, r ≤ nodeRadius i) :
    Summable (fun i : S => (nodeRadius i.val ^ 4)⁻¹) ∧
    (∑' i : S, (nodeRadius i.val ^ 4)⁻¹) ≤ 200/r^2 :=
  planar_packing_tsum (m := 2) (by decide) hr far

end Thomson.Competitor.Planar
