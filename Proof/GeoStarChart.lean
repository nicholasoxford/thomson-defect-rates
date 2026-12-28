module

public import GeoStarLabels
public import GeoStarBall

@[expose] public section

/-!
# Actual charts on the clean balls

Define a map by interpolating the oriented equilateral labels at the point
of a chord triangle that lies on the positive ray. The face choice drops
out by uniqueness of interpolation. A transition matches *all* labels of
each active sector as well as the interpolated value, with one rotation
and one translation for the entire overlap.
-/
noncomputable section
namespace Thomson.DyadicGeo
open scoped Classical

theorem RayBary.eval_motion {n : ℕ} {x : Config n} {p : Point} {i j k : Fin n}
    (r : RayBary x p i j k) (f : Fin n → ℂ) (ξ t : ℂ) :
    r.eval (fun l => ξ*f l + t) = ξ*r.eval f + t := by
  rw [r.eval_add,r.eval_const]
  simp only [RayBary.eval,Complex.real_smul]
  ring

end Thomson.DyadicGeo

namespace Thomson.FineStar.Cycle
open DyadicGeo
open scoped Classical

variable {n : ℕ} {x : Config n} {i j : Fin n} {η : ℝ}
    {y z : Fin 6 → Fin n} {φ ψ : Fin 6 → ℝ}

def chartValue (x : Config n) (i : Fin n) (y : Fin 6 → Fin n)
    (p : Point) (v : ℂ) : Prop :=
  ∃ (a : Fin 6) (r : RayBary x p i (y a) (y (a+1))), v = r.eval (label x i y)

def chart (x : Config n) (i : Fin n) (y : Fin 6 → Fin n) (p : Point) : ℂ :=
  if h : ∃ v, chartValue x i y p v then h.choose else 0

variable (c : Cycle x η i y φ) (d : Cycle x η j z ψ)

include c in
theorem chart_eval (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000)
    {p : Point} {a : Fin 6} (r : RayBary x p i (y a) (y (a+1))) :
    chart x i y p = r.eval (label x i y) := by
  have h : ∃ v, chartValue x i y p v := ⟨_,a,r,rfl⟩
  obtain ⟨b,s,e⟩ := h.choose_spec
  rw [chart,dite_eq_left h,e]
  exact c.interpolation_agree c s r unit tol (fun _ _ _ => rfl)

include c in
theorem norm_label (a : Fin 6) : ‖label x i y (y a)‖ = spacing n := by
  rw [c.label_spoke,norm_mul,Complex.norm_eq_one_of_pow_eq_one (direction_six _ _ _ _) (by decide),
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Marking.positive_spacing i)]

include c in
theorem norm_rim (a : Fin 6) :
    ‖label x i y (y (a+1)) - label x i y (y a)‖ = spacing n := by
  have hr := Complex.norm_eq_one_of_pow_eq_one (starRoot_six x i y) (by decide)
  rw [c.label_next,← mul_sub_one,← starRoot_sq,norm_mul,c.norm_label,norm_pow,hr,one_pow,mul_one]

include c in
private theorem around {a m : Fin 6} (edge : y m = j)
    (spoke : j = y a ∨ j = y (a+1)) {l : Fin n}
    (mem : l = i ∨ l = y a ∨ l = y (a+1)) :
    l = i ∨ l = j ∨ l = y (m+1) ∨ l = y (m-1) := by
  rcases spoke with h | h
  · have e := c.star.inj (edge.trans h)
    rw [e]
    rcases mem with u | u | u
    · exact .inl u
    · exact .inr (.inl (u.trans h.symm))
    · exact .inr (.inr (.inl u))
  · have e := c.star.inj (edge.trans h)
    rw [e,add_sub_cancel_right]
    rcases mem with u | u | u
    · exact .inl u
    · exact .inr (.inr (.inr u))
    · exact .inr (.inl (u.trans h.symm))

include c d in
theorem chart_motion_of_edge (unit : ∀ l, ‖x l‖ = 1) (tol : η ≤ 1/1000)
    {m k : Fin 6} (edge : y m = j) (rev : z k = i) :
    ∃ ξ t : ℂ, ξ ^ 6 = 1 ∧
      ∀ (p : Point) (a b : Fin 6)
        (r : RayBary x p i (y a) (y (a+1))) (s : RayBary x p j (z b) (z (b+1))),
        0 < r.a → 0 < s.a →
        (∀ l, l = i ∨ l = y a ∨ l = y (a+1) →
          label x i y l = ξ*label x j z l + t) ∧
        chart x i y p = ξ*chart x j z p + t := by
  obtain ⟨ξ,t,one,agreeAt⟩ := c.label_motion d unit tol edge rev
  refine ⟨ξ,t,one,?_⟩
  intro p a b r s hr hs
  have ne : i ≠ j := edge ▸ (c.star.other m).symm
  have spoke := (c.spokes_of_overlap d r s ne hr hs).1
  have agree : ∀ l, l = i ∨ l = y a ∨ l = y (a+1) →
      label x i y l = ξ*label x j z l + t :=
    fun l h => agreeAt l (c.around edge spoke h)
  refine ⟨agree,?_⟩
  rw [c.chart_eval unit tol r,d.chart_eval unit tol s,← s.eval_motion]
  exact c.interpolation_agree d r s unit tol (fun l hl _ => agree l hl)

include c d in
/-- No assumption about the distance of the centers or a pre-existing
mesh edge. One common point of the balls is enough. -/
theorem chart_motion (unit : ∀ l, ‖x l‖ = 1)
    (tol : η ≤ 1/100000) (small : spacing n ≤ 1/100) (ne : i ≠ j)
    {p : Point} (hp : ‖p‖ = 1) (hi : dist (x i) p ≤ 7/10*spacing n)
    (hj : dist (x j) p ≤ 7/10*spacing n) :
    ∃ ξ t : ℂ, ξ ^ 6 = 1 ∧
      ∀ q : Point, ‖q‖ = 1 → dist (x i) q ≤ 7/10*spacing n →
        dist (x j) q ≤ 7/10*spacing n → chart x i y q = ξ * chart x j z q + t := by
  obtain ⟨⟨m,edge⟩,⟨k,rev⟩⟩ := c.adjacent_of_near d unit tol small ne hp hi hj
  obtain ⟨ξ,t,hξ,move⟩ := c.chart_motion_of_edge d unit (by linarith) edge rev
  refine ⟨ξ,t,hξ,?_⟩
  intro q hq qi qj
  obtain ⟨a,r,hr⟩ := c.ball_cover unit tol small hq qi
  obtain ⟨b,s,hs⟩ := d.ball_cover unit tol small hq qj
  exact (move q a b r s hr hs).2

end Thomson.FineStar.Cycle
