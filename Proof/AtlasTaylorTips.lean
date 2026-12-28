module

public import AtlasTaylorDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Adjacent primitives at an endpoint

An endpoint is a common value of the two primitives once their additive
constants have been fixed. A Lipschitz bound in mixed coordinates then
gains a factor equal to the distance from the endpoint. The exact
secant of the unchanged longitude converts that distance to grid units.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar Set

variable {h W D r : ℝ}

namespace Chord

private theorem line_bound {a b M t : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (ht : t ∈ Ioo (0:ℝ) 1) : |b+t*(a-b)| ≤ M := by
  rw [show b+t*(a-b) = (1-t)*b+t*a by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos ht.1,abs_of_pos (sub_pos.mpr ht.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb (sub_pos.mpr ht.2).le)
    (mul_le_mul_of_nonneg_left ha ht.1.le)).trans_eq (by ring)

theorem StripBound.lip {e : Chord} {σ : Vec} {k x y u v : ℝ}
    (c : e.StripBound σ k h W D) (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W)
    (hu : |u| ≤ 100*W) (hv : |v| ≤ 100*W) :
    |e.glue σ x y - e.glue σ u v| ≤ gradientCost D*h*(|x-u|+|y-v|) := by
  let X (t : ℝ) := u+t*(x-u)
  let Y (t : ℝ) := v+t*(y-v)
  let F (t : ℝ) := e.glue σ (X t) (Y t)
  let G (t : ℝ) := e.dU σ (X t) (Y t)*(x-u)+e.dY σ (X t) (Y t)*(y-v)
  have der (t : ℝ) : HasDerivAt F (G t) t := by
    have dX : HasDerivAt X (x-u) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x-u)).const_add u
    have dY : HasDerivAt Y (y-v) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (y-v)).const_add v
    exact e.glue_deriv σ dX dY
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun s _ => (der s).continuousAt.continuousWithinAt) (fun s _ => der s)
  have fe : F 1 = e.glue σ x y := by simp [F,X,Y]
  have fz : F 0 = e.glue σ u v := by simp [F,X,Y]
  rw [fe,fz,sub_zero,div_one] at eq
  obtain ⟨dx,dy⟩ := c.gradient (X t) (Y t) (line_bound hx hu ht) (line_bound hy hv ht)
  rw [← eq,mul_add]
  unfold G
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right dx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right dy (abs_nonneg _))

end Chord

namespace Jet

private theorem mid {a b : ℝ} (ha : |a| ≤ 1/10000) (hb : |b| ≤ 1/10000) :
    |(a+b)/2| ≤ 1/10000 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]

theorem Range.mixed_shift {j : Jet} (c : j.Range) {u v y z : ℝ}
    (hu : |u| ≤ 1/10000) (hv : |v| ≤ 1/10000)
    (hy : |y| ≤ 1/10000) (hz : |z| ≤ 1/10000) (x₀ : ℝ) :
    |u-v| ≤ 2*|j.longitude x₀ u y - j.longitude x₀ v z| + 12*|y-z| := by
  obtain ⟨_,a,_,_,d⟩ := c.mixed_box (mid hu hv) (mid hy hz)
  have sec : j.A ((u+v)/2) ((y+z)/2)*(u-v) =
      j.longitude x₀ u y - j.longitude x₀ v z - j.C ((u+v)/2) ((y+z)/2)*(y-z) := by
    unfold longitude A C da dc
    ring
  have step := (congrArg abs sec).le.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by linarith only [a] : 0 < j.A ((u+v)/2) ((y+z)/2))] at step
  linarith only [step,mul_le_mul_of_nonneg_right a (abs_nonneg (u-v)),
    mul_le_mul_of_nonneg_right d (abs_nonneg (y-z))]

end Jet

namespace Segment

variable {e f : Segment h} {σ τ p : Vec} {u y k l : ℝ}

/-- The physical grid of the second chart, evaluated at a mixed point.
Here y is the actual height, not the displacement from either leaf center. -/
def gridX (e : Segment h) (u y : ℝ) := e.k.longitude e.x₂ u (y-e.k.z)

def mixed (e : Segment h) (σ : Vec) (u y : ℝ) :=
  e.chord.glue σ (u-e.u) (y-e.y)

theorem mixed_anchor (e : Segment h) (σ p : Vec) :
    e.mixed σ (e.k.solveU e.x₂ p.1 (p.2-e.k.z)) p.2 = e.primitive σ p := by
  simp only [mixed, Chord.glue, chord, primitive, y₁, v,
    add_sub_cancel, show e.y-e.j.z+(p.2-e.y) = p.2-e.j.z by ring,
    show e.y-e.k.z+(p.2-e.y) = p.2-e.k.z by ring]

private theorem endpoint_bounds (hp : p = e.left ∨ p = e.right) :
    let b := e.k.solveU e.x₂ p.1 (p.2-e.k.z)
    e.gridX b p.2 = p.1 ∧ |b| ≤ 1/10000 ∧ |p.2-e.k.z| ≤ 1/10000 ∧
    |b-e.u| ≤ 6*e.w ∧ |p.2-e.y| ≤ e.w := by
  obtain ⟨hr,hs⟩ := e.conditions.secant
  change |e.r| ≤ 12 at hr
  change |e.s| ≤ 1 at hs
  have er := mul_le_mul_of_nonneg_left hr e.pos.le
  have es := mul_le_mul_of_nonneg_left hs e.pos.le
  rw [← abs_of_pos e.pos, ← abs_mul, abs_of_pos e.pos] at er es
  obtain ⟨a,b,c,d⟩ := e.ends
  rcases hp with rfl | rfl
  · change e.gridX e.lo e.left.2 = e.left.1 ∧ |e.lo| ≤ _ ∧ _ ∧ |e.lo-e.u| ≤ _ ∧ _
    have L := e.krange.solveU e.loX e.loY le_rfl
    have ls : |e.lo| ≤ 28*(1/1000000) := L.2
    refine ⟨L.1,by linarith only [ls],by linarith only [e.loY],abs_le.mpr ?_,abs_le.mpr ?_⟩
    · constructor <;> linarith only [b,abs_le.mp er]
    · unfold v at d
      constructor <;> linarith only [d,abs_le.mp es,e.pos]
  · change e.gridX e.hi e.right.2 = e.right.1 ∧ |e.hi| ≤ _ ∧ _ ∧ |e.hi-e.u| ≤ _ ∧ _
    have L := e.krange.solveU e.hiX e.hiY le_rfl
    have ls : |e.hi| ≤ 28*(1/1000000) := L.2
    refine ⟨L.1,by linarith only [ls],by linarith only [e.hiY],abs_le.mpr ?_,abs_le.mpr ?_⟩
    · constructor <;> linarith only [a,abs_le.mp er]
    · unfold v at c
      constructor <;> linarith only [c,abs_le.mp es,e.pos]

theorem endpoint_error (strip : e.chord.StripBound σ k h W D) (width : e.w ≤ W)
    (hp : p = e.left ∨ p = e.right) (hu : |u| ≤ 1/10000) (hy : |y-e.k.z| ≤ 1/10000)
    (hr : r ≤ W) (hx : |e.gridX u y - p.1| ≤ r) (ht : |y-p.2| ≤ r) :
    |e.mixed σ u y - e.primitive σ p| ≤ 15*Chord.gradientCost D*h*r := by
  let b := e.k.solveU e.x₂ p.1 (p.2-e.k.z)
  obtain ⟨eq,hb,hp',du,dy⟩ := endpoint_bounds hp
  have shift : |u-b| ≤ 2*|e.gridX u y-e.gridX b p.2| + 12*|(y-e.k.z)-(p.2-e.k.z)| :=
    e.krange.mixed_shift hu hb hy hp' e.x₂
  change e.gridX b p.2 = _ at eq
  rw [eq,sub_sub_sub_cancel_right] at shift
  have ub : |u-b| ≤ 14*r := by linarith only [shift,hx,ht]
  have bw : |b-e.u| ≤ 100*W := by
    change |b-e.u| ≤ 6*e.w at du
    linarith only [du,width,e.pos]
  have pw : |p.2-e.y| ≤ 100*W := by linarith only [dy,width,e.pos]
  have uw : |u-e.u| ≤ 100*W := by
    refine (abs_sub_le _ b _).trans ?_
    change |b-e.u| ≤ 6*e.w at du
    linarith only [ub,du,hr,width,e.pos]
  have yw : |y-e.y| ≤ 100*W := by
    refine (abs_sub_le _ p.2 _).trans ?_
    linarith only [ht,dy,hr,width,e.pos]
  have lip := strip.lip uw yw bw pw
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at lip
  have g := (abs_nonneg _).trans (strip.gradient _ _ uw yw).1
  rw [← e.mixed_anchor σ p]
  exact lip.trans ((mul_le_mul_of_nonneg_left
    (show |u-b|+|y-p.2| ≤ 15*r by linarith only [ub,ht]) g).trans_eq (by ring))

/-- Uniform gain at a common physical endpoint. The two segment records
share the unchanged grid and use arbitrary, possibly different periods. -/
theorem tip_error (first : e.chord.StripBound σ k h W D)
    (second : f.chord.StripBound τ l h W D)
    (ew : e.w ≤ W) (fw : f.w ≤ W) (join : e.right = f.left)
    (same : e.k = f.k) (origin : e.x₂ = f.x₂)
    (eq : e.primitive σ e.right + k = f.primitive τ f.left + l)
    (hu : |u| ≤ 1/10000) (hy : |y-e.k.z| ≤ 1/10000) (hr : r ≤ W)
    (hx : |e.gridX u y - e.right.1| ≤ r) (ht : |y-e.right.2| ≤ r) :
    |(e.mixed σ u y + k) - (f.mixed τ u y + l)| ≤ 30*Chord.gradientCost D*h*r := by
  have one := endpoint_error first ew (Or.inr rfl) hu hy hr hx ht
  rw [gridX,same,origin,join] at hx
  rw [same] at hy
  rw [join] at ht
  have two := endpoint_error second fw (Or.inl rfl) hu hy hr hx ht
  refine abs_le.mpr ?_
  constructor <;> linarith only [abs_le.mp one,abs_le.mp two,eq]

end Segment
end Thomson.Competitor.Cylinder
