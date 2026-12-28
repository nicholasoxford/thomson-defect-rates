module

public import GeoStarOrientation
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Consistent equilateral labels on the balls

The sign of each fan chooses a positive or negative sixth turn. When the
two cyclic lists at a common spoke traverse their common faces in the
same order, their signs are opposite. Reversing the order gives equal
signs. Thus one oriented rigid motion matches both incident triangles.
-/
noncomputable section
namespace Thomson.FineStar.Cycle
open DyadicGeo Real
open scoped Classical

def sixthTurn : ℂ := ⟨1/2, √3/2⟩

theorem sixthTurn_sq : sixthTurn ^ 2 = sixthTurn - 1 := by
  rw [pow_two]
  apply Complex.ext
  · simp only [sixthTurn,Complex.mul_re,Complex.sub_re,Complex.one_re]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · simp only [sixthTurn,Complex.mul_im,Complex.sub_im,Complex.one_im]
    ring

variable {n : ℕ} {x : Config n} {i j : Fin n} {η : ℝ}
    {y z : Fin 6 → Fin n} {φ ψ : Fin 6 → ℝ}

def starRoot (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) : ℂ :=
  if forward x i y then sixthTurn else 1-sixthTurn

theorem starRoot_sq (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) :
    starRoot x i y ^ 2 = starRoot x i y - 1 := by
  unfold starRoot
  split
  · exact sixthTurn_sq
  · linear_combination sixthTurn_sq

theorem starRoot_six (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) :
    starRoot x i y ^ 6 = 1 := by
  have h : starRoot x i y ^ 3 = -1 := by
    rw [pow_succ,starRoot_sq,sub_mul,one_mul,← pow_two,starRoot_sq]
    ring
  rw [show 6 = 3*2 by rfl,pow_mul,h]
  norm_num

def direction (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) (a : Fin 6) : ℂ :=
  starRoot x i y ^ a.val

theorem direction_six (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) (a : Fin 6) :
    direction x i y a ^ 6 = 1 := by
  rw [direction,← pow_mul,Nat.mul_comm,pow_mul,starRoot_six,one_pow]

theorem direction_next (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) (a : Fin 6) :
    direction x i y (a+1) = direction x i y a * starRoot x i y := by
  unfold direction
  rw [← pow_succ]
  fin_cases a
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (starRoot_six x i y).symm

theorem direction_prev (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) (a : Fin 6) :
    direction x i y (a-1) = direction x i y a * (1-starRoot x i y) := by
  have h := direction_next x i y (a-1)
  rw [sub_add_cancel] at h
  rw [h,mul_assoc,mul_sub,mul_one,← pow_two,starRoot_sq,sub_sub_cancel,mul_one]

/-- The value off the six neighbors is zero, including at the center. -/
def label (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) (l : Fin n) : ℂ :=
  if h : ∃ a, y a = l then (spacing n : ℂ) * direction x i y h.choose else 0

variable (c : Cycle x η i y φ) (d : Cycle x η j z ψ)

include c in
theorem label_center : label x i y i = 0 := by
  have h : ¬ ∃ a, y a = i := fun ⟨a,ha⟩ => c.star.other a ha
  rw [label,dite_eq_right h]

include c in
theorem label_spoke (a : Fin 6) :
    label x i y (y a) = (spacing n : ℂ) * direction x i y a := by
  have h : ∃ b, y b = y a := ⟨a,rfl⟩
  rw [label,dite_eq_left h,c.star.inj h.choose_spec]

include c in
theorem label_next (a : Fin 6) :
    label x i y (y (a+1)) = label x i y (y a) * starRoot x i y := by
  rw [c.label_spoke,c.label_spoke,direction_next,mul_assoc]

include c in
theorem label_prev (a : Fin 6) :
    label x i y (y (a-1)) = label x i y (y a) * (1-starRoot x i y) := by
  rw [c.label_spoke,c.label_spoke,direction_prev,mul_assoc]

include c d in
private theorem order_match (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000)
    {a b : Fin 6} (edge : y a = j) (rev : z b = i) :
    (y (a+1) = z (b+1) ∧ y (a-1) = z (b-1) ∧ starRoot x i y = 1-starRoot x j z) ∨
    (y (a+1) = z (b-1) ∧ y (a-1) = z (b+1) ∧ starRoot x i y = starRoot x j z) := by
  have ne : j ≠ i := edge ▸ c.star.other a
  have distinct : x i ≠ x j := dist_pos.mp
    ((mul_pos (by linarith : 0 < 1-η) (Marking.positive_spacing i)).trans_le
      (c.star.pass.1 j ne))
  have left := c.forward_iff unit tol a
  rw [edge] at left
  rcases c.matching_of_reverse d distinct edge rev with ⟨next,prev⟩ | ⟨next,prev⟩
  · refine .inl ⟨next,prev,?_⟩
    have right := d.forward_iff unit tol b
    rw [rev,← next,orientedVolume_swap] at right
    have nz := volume_nonzero (c.triple_independent unit tol a)
    rw [edge] at nz
    unfold starRoot
    rcases lt_or_gt_of_ne nz with neg | pos
    · rw [ite_eq_right (mt left.mp (not_lt.mpr neg.le)),ite_eq_left (right.mpr (neg_pos.mpr neg))]
    · rw [ite_eq_left (left.mpr pos),ite_eq_right (mt right.mp (not_lt.mpr (neg_nonpos.mpr pos.le)))]
      ring
  · refine .inr ⟨next,prev,?_⟩
    have right := d.forward_iff unit tol (b-1)
    rw [sub_add_cancel,rev,← next,orientedVolume_last,orientedVolume_swap,neg_neg] at right
    unfold starRoot
    rw [propext (left.trans right.symm)]

include c d in
/-- A *single* isometry with sixth-root linear part matches the center,
the shared spoke and both flanking vertices. -/
theorem label_motion (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000)
    {a b : Fin 6} (edge : y a = j) (rev : z b = i) :
    ∃ ξ t : ℂ, ξ ^ 6 = 1 ∧
      ∀ l, l = i ∨ l = j ∨ l = y (a+1) ∨ l = y (a-1) →
        label x i y l = ξ * label x j z l + t := by
  let u := direction x i y a
  let v := direction x j z b
  have hv : v ^ 6 = 1 := direction_six _ _ _ _
  have vn : v ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  let ξ := -(u/v)
  have hξ : ξ ^ 6 = 1 := by
    rw [show ξ = -(u/v) from rfl,Even.neg_pow (by decide : Even 6),div_pow,
      show u ^ 6 = 1 from direction_six _ _ _ _,hv,div_one]
  have opposite : ξ * label x j z i = -label x i y j := by
    have hj : label x i y j = (spacing n : ℂ)*u := edge ▸ c.label_spoke a
    have hi : label x j z i = (spacing n : ℂ)*v := rev ▸ d.label_spoke b
    rw [hj,hi]
    unfold ξ
    field_simp
  refine ⟨ξ,label x i y j,hξ,?_⟩
  have next := c.label_next a
  have prev := c.label_prev a
  have next' := d.label_next b
  have prev' := d.label_prev b
  rw [edge] at next prev
  rw [rev] at next' prev'
  intro l hl
  rcases hl with e | e | e | e
  · rw [e,c.label_center,opposite,neg_add_cancel]
  · rw [e,d.label_center,mul_zero,zero_add]
  · rw [e,next]
    rcases c.order_match d unit tol edge rev with ⟨eq,_,turn⟩ | ⟨eq,_,turn⟩
    · rw [eq,next',← mul_assoc,opposite,turn]
      ring
    · rw [eq,prev',← mul_assoc,opposite,turn]
      ring
  · rw [e,prev]
    rcases c.order_match d unit tol edge rev with ⟨_,eq,turn⟩ | ⟨_,eq,turn⟩
    · rw [eq,prev',← mul_assoc,opposite,turn]
      ring
    · rw [eq,next',← mul_assoc,opposite,turn]
      ring

end Thomson.FineStar.Cycle
