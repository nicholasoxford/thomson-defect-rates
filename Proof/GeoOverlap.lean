module

public import FineStar
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Overlap of projected stars via positive barycentric weights

The intended local domains are the chord balls of radius 0.7σ about unmarked
sites. On an anchored component away from the marks, GeoCollar.propagate
covers every point with such balls. In the gnomonic view of a clean center,
the ball has radius below 0.71σ. Each consecutive rim segment has projection
onto the sector bisector at least 0.99σ cos(0.55) > 0.8σ. Thus the ray through
a ball point meets a consecutive triangle with positive center weight. Those
geometric facts explain the inputs below. This file proves the overlap step.

Two such charts can meet only across mutual spokes. At every point of the
overlap the active vertices lie on both triangles, even on a common edge.
Once the developed values are matched on shared labels, interpolation agrees.
This uses no completion of the stars to a global triangulation.

For passage to an entire small disk one may transport placements along
straight segments from its gnomonic center. Cover each segment by finitely
many closed subintervals with chosen open ball charts. With fixed end charts,
refinements and changes of labels preserve the product of transitions by the
triple-overlap cocycle. The same finite choices work for nearby segments by
compactness. This local passage still requires the geometric cover and the
construction of the transition motions.
-/
noncomputable section
namespace Thomson.DyadicGeo
open EmptyCap FineStar

variable {n : ℕ} {x : Config n} {p : Point} {i j k i' j' k' : Fin n}

/-- Where the positive ray through p meets a chord triangle. -/
structure RayBary (x : Config n) (p : Point) (i j k : Fin n) where
  scale : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  scale_pos : 0 < scale
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  c_nonneg : 0 ≤ c
  total : a + b + c = 1
  ray : scale • p = a • x i + b • x j + c • x k

namespace RayBary

variable (r : RayBary x p i j k) (s : RayBary x p i' j' k')

def Positive (l : Fin n) : Prop :=
  (l = i ∧ 0 < r.a) ∨ (l = j ∧ 0 < r.b) ∨ (l = k ∧ 0 < r.c)

theorem vertex {l : Fin n} (h : r.Positive l) : l = i ∨ l = j ∨ l = k := by
  rcases h with h | h | h
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr h.1)

/-- A single supporting plane bounds every other chord triangle on the
same ray. At equality, every vertex used with positive weight is on the plane. -/
theorem compare (h : StrictSupport x i j k) :
    s.scale ≤ r.scale ∧
    (s.scale = r.scale → ∀ l, s.Positive l → l = i ∨ l = j ∨ l = k) := by
  obtain ⟨_,_,_,u,t,_,ht,hi,hj,hk,strict⟩ := h
  have upper (l : Fin n) : inner ℝ u (x l) ≤ t := by
    by_cases a : l = i
    · exact a.symm ▸ hi.le
    by_cases b : l = j
    · exact b.symm ▸ hj.le
    by_cases c : l = k
    · exact c.symm ▸ hk.le
    exact (strict l a b c).le
  have plane : r.scale * inner ℝ u p = t := by
    rw [← real_inner_smul_right,r.ray,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,hi,hj,hk,
      ← add_mul,← add_mul,r.total,one_mul]
  have up : 0 < inner ℝ u p :=
    pos_of_mul_pos_right (plane.symm ▸ ht) r.scale_pos.le
  have other : s.scale * inner ℝ u p =
      s.a * inner ℝ u (x i') + s.b * inner ℝ u (x j') + s.c * inner ℝ u (x k') := by
    rw [← real_inner_smul_right,s.ray,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
  have total : s.a*t + s.b*t + s.c*t = t := by rw [← add_mul,← add_mul,s.total,one_mul]
  have ha := mul_le_mul_of_nonneg_left (upper i') s.a_nonneg
  have hb := mul_le_mul_of_nonneg_left (upper j') s.b_nonneg
  have hc := mul_le_mul_of_nonneg_left (upper k') s.c_nonneg
  constructor
  · apply le_of_mul_le_mul_right _ up
    rw [other,plane,← total]
    exact add_le_add (add_le_add ha hb) hc
  intro eq l hl
  rw [eq,plane] at other
  by_contra! miss
  have gap := strict l miss.1 miss.2.1 miss.2.2
  rcases hl with ⟨e,pa⟩ | ⟨e,pb⟩ | ⟨e,pc⟩
  · rw [e] at gap
    linarith only [mul_lt_mul_of_pos_left gap pa,hb,hc,other,total]
  · rw [e] at gap
    linarith only [ha,mul_lt_mul_of_pos_left gap pb,hc,other,total]
  · rw [e] at gap
    linarith only [ha,hb,mul_lt_mul_of_pos_left gap pc,other,total]

theorem overlap (h : StrictSupport x i j k) (h' : StrictSupport x i' j' k') :
    r.scale = s.scale ∧
    (∀ l, r.Positive l → l = i' ∨ l = j' ∨ l = k') ∧
    (∀ l, s.Positive l → l = i ∨ l = j ∨ l = k) := by
  have left := r.compare s h
  have right := s.compare r h'
  have eq := le_antisymm right.1 left.1
  exact ⟨eq,right.2 eq,left.2 eq.symm⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def eval (f : Fin n → E) : E := r.a • f i + r.b • f j + r.c • f k

theorem eval_congr {f g : Fin n → E} (h : ∀ l, r.Positive l → f l = g l) :
    r.eval f = r.eval g := by
  have same (v : ℝ) (l : Fin n) (hv : 0 ≤ v) (hl : 0 < v → r.Positive l) :
      v • f l = v • g l := by
    rcases hv.eq_or_lt with eq | pos
    · rw [← eq,zero_smul,zero_smul]
    · rw [h _ (hl pos)]
  rw [eval,eval,same r.a i r.a_nonneg (fun h => .inl ⟨rfl,h⟩),
    same r.b j r.b_nonneg (fun h => .inr (.inl ⟨rfl,h⟩)),
    same r.c k r.c_nonneg (fun h => .inr (.inr ⟨rfl,h⟩))]

theorem eval_const (v : E) : r.eval (fun _ => v) = v := by
  simp only [eval,← add_smul,r.total,one_smul]

theorem eval_add (f g : Fin n → E) :
    r.eval (fun l => f l + g l) = r.eval f + r.eval g := by
  simp only [eval,smul_add]
  abel

theorem eval_smul (f : Fin n → ℝ) (v : E) :
    r.eval (fun l => f l • v) = r.eval f • v := by
  simp only [eval,smul_smul,smul_eq_mul,add_smul]

private def atLabel (j l : Fin n) : ℝ := if l = j then 1 else 0

private theorem expand (h : StrictSupport x i' j' k')
    (cover : ∀ l, r.Positive l → l = i' ∨ l = j' ∨ l = k') (f : Fin n → E) :
    r.eval f = f i' + r.eval (atLabel j') • (f j' - f i') +
      r.eval (atLabel k') • (f k' - f i') := by
  calc
    _ = r.eval (fun l => f i' + atLabel j' l • (f j' - f i') +
        atLabel k' l • (f k' - f i')) := by
      apply r.eval_congr
      intro l hl
      rcases cover l hl with e | e | e <;>
        simp [e,atLabel,h.1,h.2.1,h.2.2.1,h.2.2.1.symm]
    _ = _ := by rw [eval_add,eval_add,eval_const,eval_smul,eval_smul]

/-- Uniqueness for interpolation of *any* label data. Only the two
edge vectors in the first triangle need an independence proof. -/
theorem eval_eq (h : StrictSupport x i j k) (h' : StrictSupport x i' j' k')
    (indep : LinearIndependent ℝ ![x j - x i, x k - x i]) (f : Fin n → E) :
    r.eval f = s.eval f := by
  obtain ⟨eq,_,cover⟩ := r.overlap s h h'
  have same : r.eval x = s.eval x := r.ray.symm.trans ((congrArg (· • p) eq).trans s.ray)
  rw [r.expand h (fun _ hl => r.vertex hl),s.expand h cover] at same
  have zero : (r.eval (atLabel j) - s.eval (atLabel j)) • (x j - x i) +
      (r.eval (atLabel k) - s.eval (atLabel k)) • (x k - x i) = 0 := by
    rw [sub_smul,sub_smul]
    convert sub_eq_zero.mpr same using 1
    abel
  rw [Fintype.linearIndependent_iff] at indep
  let a : Fin 2 → ℝ := ![r.eval (atLabel j) - s.eval (atLabel j),
    r.eval (atLabel k) - s.eval (atLabel k)]
  have coeff := indep a (by rw [Fin.sum_univ_two]; exact zero)
  have hj : r.eval (atLabel j) = s.eval (atLabel j) := sub_eq_zero.mp (coeff 0)
  have hk : r.eval (atLabel k) = s.eval (atLabel k) := sub_eq_zero.mp (coeff 1)
  rw [r.expand h (fun _ hl => r.vertex hl),s.expand h cover,hj,hk]

end RayBary
end Thomson.DyadicGeo

namespace Thomson.FineStar.Cycle
open DyadicGeo

variable {n : ℕ} {x : Config n} {p : Point} {i i' : Fin n} {η : ℝ}
    {y z : Fin 6 → Fin n} {φ ψ : Fin 6 → ℝ}
    (c : Cycle x η i y φ) (d : Cycle x η i' z ψ) {a b : Fin 6}
    (r : RayBary x p i (y a) (y (a+1))) (s : RayBary x p i' (z b) (z (b+1)))

include c d in
theorem spokes_of_overlap (ne : i ≠ i') (hr : 0 < r.a) (hs : 0 < s.a) :
    (i' = y a ∨ i' = y (a+1)) ∧ (i = z b ∨ i = z (b+1)) := by
  obtain ⟨_,left,right⟩ := r.overlap s (c.caps a) (d.caps b)
  exact ⟨(right i' (.inl ⟨rfl,hs⟩)).resolve_left ne.symm,
    (left i (.inl ⟨rfl,hr⟩)).resolve_left ne⟩

include c d in
/-- Label values may differ outside the shared triangle or edge.
Applies also to two sectors of the same star. -/
theorem interpolation_agree {E : Type*} [AddCommGroup E] [Module ℝ E]
    (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000) {f g : Fin n → E}
    (agree : ∀ l, (l = i ∨ l = y a ∨ l = y (a+1)) →
      (l = i' ∨ l = z b ∨ l = z (b+1)) → f l = g l) :
    r.eval f = s.eval g := by
  have h := c.caps a
  have h' := d.caps b
  have left := (r.overlap s h h').2.1
  exact (r.eval_congr fun l hl => agree l (r.vertex hl) (left l hl)).trans
    (r.eval_eq s h h' (c.exposed unit tol a).1 g)

end Thomson.FineStar.Cycle
