module

public import AtlasTaylor

@[expose] public section

/-!
# Propagating the midpoint and endpoint bounds

If the midpoint Hessian error times W is at most D h, the Hessian
error on the enlarged strip is at most C(D) h/W. The gradient is
O(h) there and the additive constant chosen by endpoint balancing gives
a primitive of size O(Wh). These estimates use only algebraic identities
for the two cubics, in unchanged mixed coordinates.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

namespace Chord

variable {e : Chord} {W E D h x y : ℝ} {σ : Vec}

/-- The width budget W may be larger than the particular segment. -/
structure Collar (e : Chord) (σ : Vec) (h W D : ℝ) : Prop where
  good : e.Conditions h
  pos : 0 < h
  width : e.w ≤ W
  short : W ≤ 1
  square : W^2 ≤ 4*h
  mesh : 2000*(1+size)^2*h ≤ 1
  close : |σ.1-e.τ.1| ≤ (1+size)*h ∧ |σ.2-e.τ.2| ≤ (1+size)*h
  midpoint : ∃ E, e.Hessian E ∧ E*W ≤ D*h

theorem Conditions.collar (c : e.Conditions h) (hh : 0 < h) (hw : e.w ≤ W)
    (hs : W ≤ 1) (sq : W^2 ≤ 4*h) (small : 2000*(1+size)^2*h ≤ 1)
    (hes : e.Hessian E) (cost : E*W ≤ D*h) {up : Bool} {i : Index}
    (pick : Rounded h (e.aim h up) i) : e.Collar (h • node i) h W D := by
  let k := if up then size*h else -(size*h)
  have pos : 0 < size := by unfold size; positivity
  have hk : |k| = size*h := by
    unfold k
    split <;> simp [abs_of_pos hh,abs_of_pos pos,abs_mul]
  have step {a d r : ℝ} (d1 : |d| ≤ 1) (p : |a-(r+k*d)| ≤ h) :
      |a-r| ≤ (1+size)*h := by
    have q : |k*d| ≤ size*h := by
      rw [abs_mul, hk]
      exact mul_le_of_le_one_right (by positivity) d1
    rw [show a-r = a-(r+k*d)+k*d by ring]
    exact (abs_add_le _ _).trans ((add_le_add p q).trans_eq (by ring))
  obtain ⟨d₁,d₂,_⟩ := c.direction_gain
  exact ⟨c,hh,hw,hs,sq,small,⟨step d₁ pick.1,step d₂ pick.2⟩,E,hes,cost⟩

def hessianCost (D : ℝ) := D+300*(1+size)+480000
def midCost := 7*(1+size)+1
def gradientCost (D : ℝ) := midCost+200*hessianCost D
def stepCost (D : ℝ) := 200*midCost+20000*hessianCost D
def valueCost (D : ℝ) := allowance+2*stepCost D

namespace Collar

theorem width_pos (c : e.Collar σ h W D) : 0 < W := c.good.pos.trans_le c.width

private theorem hessian_bound {a b d f g l t : ℝ} (c : e.Collar σ h W D)
    (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W)
    (ha : |a| ≤ E) (he : E*W ≤ D*h)
    (hb : |b| ≤ 300) (hd : |d| ≤ 300) (hf : |f| ≤ 300) (hg : |g| ≤ 300)
    (hl : |l| ≤ 300) (ht : |t| ≤ (1+size)*h) :
    |a-b*t+(d-f)*x+(g-l)*y| * W ≤ hessianCost D*h := by
  have wp := c.width_pos
  have p := c.pos
  have est : |a-b*t+(d-f)*x+(g-l)*y| ≤ E+300*((1+size)*h)+120000*W := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    simp only [abs_mul]
    have u := (abs_sub d f).trans (add_le_add hd hf)
    have v := (abs_sub g l).trans (add_le_add hg hl)
    have one := mul_le_mul hb ht (abs_nonneg _) (by norm_num)
    have two := mul_le_mul u hx (abs_nonneg _) (by norm_num)
    have three := mul_le_mul v hy (abs_nonneg _) (by norm_num)
    linarith only [one,two,three,ha]
  refine (mul_le_mul_of_nonneg_right est wp.le).trans ?_
  have base : 0 ≤ (1+size)*h := by unfold size; positivity
  unfold hessianCost
  linarith only [he,c.square,mul_le_of_le_one_right base c.short]

theorem hessian (c : e.Collar σ h W D) (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W) :
    |e.dA σ x y| * W ≤ hessianCost D*h ∧
    |e.dB σ x y| * W ≤ hessianCost D*h ∧
    |e.dC σ x y| * W ≤ hessianCost D*h := by
  obtain ⟨_,⟨a,b,f⟩,cost⟩ := c.midpoint
  obtain ⟨l,m,n,o⟩ := c.good.first.third_bounds
  obtain ⟨l',m',n',o'⟩ := c.good.second.third_bounds
  rw [dA_step,dB_step,dC_step]
  exact ⟨c.hessian_bound hx hy a cost m m m' n n' c.close.1,
    c.hessian_bound hx hy b cost l l l' m m' c.close.1,
    c.hessian_bound hx hy f cost n n n' o o' c.close.1⟩

theorem center_gradient (c : e.Collar σ h W D) :
    |e.dU σ 0 0| ≤ midCost*h ∧ |e.dY σ 0 0| ≤ midCost*h := by
  obtain ⟨d,s⟩ := c.close
  obtain ⟨l,m,_⟩ := c.good.first.third_bounds
  have p := c.pos
  have a : |-e.a| ≤ 6 := by
    rw [abs_neg,abs_of_pos (by linarith only [c.good.A] : 0 < e.a)]
    exact c.good.top
  have t {b : ℝ} (hb : |b| ≤ 300) : |b*(σ.1-e.τ.1)^2/2| ≤ h := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have q := mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) d 2)
      (sq_nonneg _) (by norm_num)
    linarith only [q,p,mul_le_mul_of_nonneg_right c.mesh p.le]
  rw [dU_mid, dY_mid, midCost]
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (t l)).trans ?_)
    rw [abs_mul]
    have b := mul_le_mul c.good.B d (abs_nonneg _) (by norm_num)
    have nn : 0 ≤ (1+size)*h := (abs_nonneg _).trans d
    linarith only [s,b,nn]
  · refine (abs_add_le _ _).trans ((add_le_add le_rfl (t m)).trans ?_)
    rw [abs_mul]
    have b := mul_le_mul a d (abs_nonneg _) (by norm_num)
    have nn : 0 ≤ (1+size)*h := (abs_nonneg _).trans d
    linarith only [b,nn]

private theorem pair {a b M : ℝ} (ha : |a| * W ≤ M) (hb : |b| * W ≤ M)
    (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W) : |a*x+b*y| ≤ 200*M := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hx (abs_nonneg a),
    mul_le_mul_of_nonneg_left hy (abs_nonneg b)]

private theorem inc {a b d f M : ℝ}
    (ha : |a| * W ≤ M) (hb : |b| * W ≤ M) (hd : |d| * W ≤ M) (hf : |f| * W ≤ M)
    (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W) :
    |((a+b)*x+(d+f)*y)/2| ≤ 200*M := by
  rw [show (a+b)*x+(d+f)*y = (a*x+d*y)+(b*x+f*y) by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_add_le (a*x+d*y) (b*x+f*y),pair ha hd hx hy,pair hb hf hx hy]

theorem gradient (c : e.Collar σ h W D) (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W) :
    |e.dU σ x y| ≤ gradientCost D*h ∧ |e.dY σ x y| ≤ gradientCost D*h := by
  have zero : |(0:ℝ)| ≤ 100*W := by rw [abs_zero]; have := c.width_pos; positivity
  obtain ⟨a,b,f⟩ := c.hessian zero zero
  obtain ⟨a',b',f'⟩ := c.hessian hx hy
  obtain ⟨u,v⟩ := c.center_gradient
  rw [gradientCost]
  constructor
  · have step := inc b b' a a' hx hy
    rw [← e.dU_step] at step
    have sum := abs_add_le (e.dU σ x y - e.dU σ 0 0) (e.dU σ 0 0)
    rw [sub_add_cancel] at sum
    linarith only [sum,u,step]
  · have step := inc a a' f f' hx hy
    rw [← e.dY_step] at step
    have sum := abs_add_le (e.dY σ x y - e.dY σ 0 0) (e.dY σ 0 0)
    rw [sub_add_cancel] at sum
    linarith only [sum,v,step]

private theorem quadratic {a b d M : ℝ}
    (ha : |a| * W ≤ M) (hb : |b| * W ≤ M) (hd : |d| * W ≤ M)
    (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W) :
    |secondForm a b d x y| ≤ 40000*M*W := by
  rw [secondForm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have nn := (abs_nonneg _).trans hx
  have xx := mul_le_mul hx (pair hb ha hx hy) (abs_nonneg _) nn
  have yy := mul_le_mul hy (pair ha hd hx hy) (abs_nonneg _) nn
  linarith only [xx,yy]

theorem change (c : e.Collar σ h W D) (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W) :
    |e.glue σ x y - e.glue σ 0 0| ≤ stepCost D*h*W := by
  have wp := c.width_pos
  have zero : |(0:ℝ)| ≤ 100*W := by rw [abs_zero]; positivity
  obtain ⟨a,b,f⟩ := c.hessian zero zero
  obtain ⟨a',b',f'⟩ := c.hessian hx hy
  obtain ⟨u,v⟩ := c.center_gradient
  have lin := pair (mul_le_mul_of_nonneg_right u wp.le)
    (mul_le_mul_of_nonneg_right v wp.le) hx hy
  rw [glue_step,stepCost]
  refine (abs_add_le _ _).trans ((add_le_add lin le_rfl).trans ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
  have one := quadratic a b f hx hy
  have two := quadratic a' b' f' hx hy
  have tri := abs_add_le (2*secondForm (e.dA σ 0 0) (e.dB σ 0 0) (e.dC σ 0 0) x y)
    (secondForm (e.dA σ x y) (e.dB σ x y) (e.dC σ x y) x y)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
  linarith only [one,two,tri]

theorem value (c : e.Collar σ h W D) (hx : |x| ≤ 100*W) (hy : |y| ≤ 100*W)
    {k : ℝ} (left : |e.glue σ (-(e.w*e.r/2)) (-(e.w*e.s/2)) + k| ≤ bound W h) :
    |e.glue σ x y+k| ≤ valueCost D*h*W := by
  have fit {r : ℝ} (hr : |r| ≤ 12) : |-(e.w*r/2)| ≤ 100*W := by
    rw [abs_neg,abs_div,abs_mul,abs_of_pos c.good.pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have mul := mul_le_mul_of_nonneg_left hr c.good.pos.le
    linarith only [mul,c.width,c.good.pos]
  obtain ⟨r,s⟩ := c.good.secant
  have lc := c.change (fit r) (fit (s.trans (by norm_num)))
  have step := c.change hx hy
  rw [bound] at left
  rw [valueCost,abs_le]
  constructor <;> linarith only [abs_le.mp lc,abs_le.mp step,abs_le.mp left]

end Collar

/-- A uniform C² bound on the entire enlarged mixed interval, with
the mesh and width factors on the same side as in the seam estimates. -/
structure StripBound (e : Chord) (σ : Vec) (k h W D : ℝ) : Prop where
  value : ∀ x y, |x| ≤ 100*W → |y| ≤ 100*W → |e.glue σ x y+k| ≤ valueCost D*h*W
  gradient : ∀ x y, |x| ≤ 100*W → |y| ≤ 100*W →
    |e.dU σ x y| ≤ gradientCost D*h ∧ |e.dY σ x y| ≤ gradientCost D*h
  hessian : ∀ x y, |x| ≤ 100*W → |y| ≤ 100*W →
    |e.dA σ x y| * W ≤ hessianCost D*h ∧
    |e.dB σ x y| * W ≤ hessianCost D*h ∧
    |e.dC σ x y| * W ≤ hessianCost D*h

end Chord

namespace Segment
variable {h W D E k : ℝ} {i : Index} (e : Segment h)

theorem stripBound (hh : 0 < h) (hw : e.w ≤ W) (hs : W ≤ 1)
    (sq : W^2 ≤ 4*h) (small : 2000*(1+Chord.size)^2*h ≤ 1)
    (hes : e.chord.Hessian E) (cost : E*W ≤ D*h)
    (pick : ∃ b : Bool, Rounded h (e.chord.aim h b) i)
    (left : |e.primitive (h • node i) e.left+k| ≤ Chord.bound W h) :
    e.chord.StripBound (h • node i) k h W D := by
  obtain ⟨_,chosen⟩ := pick
  have c := e.conditions.collar hh hw hs sq small hes cost chosen
  rw [← e.glue_left] at left
  exact ⟨fun _ _ hx hy => c.value hx hy left, fun _ _ => c.gradient, fun _ _ => c.hessian⟩

end Segment
end Thomson.Competitor.Cylinder
