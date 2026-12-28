module

public import RadialJet

@[expose] public section

/-!
# Multiplying four derivatives by the degree-seven transition polynomial

The polynomial here is continued on the whole line. At the junctions
only the derivatives through order three agree with the constant pieces.
-/
noncomputable section
namespace Thomson.Email.Jet4
open Real Set

private def product (p f : Jet4) : Jet4 where
  v r := p.v r * f.v r
  d r := p.d r * f.v r + p.v r * f.d r
  e r := p.e r * f.v r + 2*(p.d r * f.d r) + p.v r * f.e r
  g r := p.g r * f.v r + 3*(p.e r * f.d r) + 3*(p.d r * f.e r) + p.v r * f.g r
  k r := p.k r * f.v r + 4*(p.g r * f.d r) + 6*(p.e r * f.e r) +
    4*(p.d r * f.g r) + p.v r * f.k r

private theorem product_smooth {p f : Jet4} {r : ℝ} (a : p.Smooth r) (b : f.Smooth r) :
    (product p f).Smooth r := by
  constructor
  · exact a.d0.mul b.d0
  · apply ((a.d1.mul b.d0).add (a.d0.mul b.d1)).congr_deriv
    simp only [product]
    ring
  · apply (((a.d2.mul b.d0).add ((a.d1.mul b.d1).const_mul 2)).add
      (a.d0.mul b.d2)).congr_deriv
    simp only [product]
    ring
  · apply ((((a.d3.mul b.d0).add ((a.d2.mul b.d1).const_mul 3)).add
      ((a.d1.mul b.d2).const_mul 3)).add (a.d0.mul b.d3)).congr_deriv
    simp only [product]
    ring
  · exact ((((a.c4.mul b.d0.continuousAt).add
      (continuousAt_const.mul (a.d3.continuousAt.mul b.d1.continuousAt))).add
      (continuousAt_const.mul (a.d2.continuousAt.mul b.d2.continuousAt))).add
      (continuousAt_const.mul (a.d1.continuousAt.mul b.d3.continuousAt))).add
      (a.d0.continuousAt.mul b.c4)

private theorem product_bound {p f : Jet4} {r b : ℝ}
    (a : p.Bound r 100000) (h : f.Bound r b) :
    (product p f).Bound r (10000000*b) := by
  have hp : 0 ≤ b := (abs_nonneg _).trans h.b0
  have pair {x y : ℝ} (hx : |x| ≤ 100000) (hy : |y| ≤ b) :
      -(100000*b) ≤ x*y ∧ x*y ≤ 100000*b := by
    rw [← abs_le,abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  constructor <;> simp only [product, abs_le]
  · constructor <;> linarith only [hp,pair a.b0 h.b0]
  · constructor <;> linarith only [hp,pair a.b1 h.b0,pair a.b0 h.b1]
  · constructor <;> linarith only [hp,pair a.b2 h.b0,pair a.b1 h.b1,pair a.b0 h.b2]
  · constructor <;> linarith only [hp,pair a.b3 h.b0,pair a.b2 h.b1,pair a.b1 h.b2,
      pair a.b0 h.b3]
  · constructor <;> linarith only [hp,pair a.b4 h.b0,pair a.b3 h.b1,pair a.b2 h.b2,
      pair a.b1 h.b3,pair a.b0 h.b4]

private def poly (a : ℝ) : Jet4 where
  v r := 35*(r-a)^4 - 84*(r-a)^5 + 70*(r-a)^6 - 20*(r-a)^7
  d r := 140*(r-a)^3 - 420*(r-a)^4 + 420*(r-a)^5 - 140*(r-a)^6
  e r := 420*(r-a)^2 - 1680*(r-a)^3 + 2100*(r-a)^4 - 840*(r-a)^5
  g r := 840*(r-a) - 5040*(r-a)^2 + 8400*(r-a)^3 - 4200*(r-a)^4
  k r := 840 - 10080*(r-a) + 25200*(r-a)^2 - 16800*(r-a)^3

private theorem poly_smooth (a r : ℝ) : (poly a).Smooth r := by
  have h : HasDerivAt (fun x => x-a) 1 r := (hasDerivAt_id' r).sub_const _
  constructor
  · apply (((((h.pow 4).const_mul 35).sub ((h.pow 5).const_mul 84)).add
      ((h.pow 6).const_mul 70)).sub ((h.pow 7).const_mul 20)).congr_deriv
    simp only [poly]
    ring
  · apply (((((h.pow 3).const_mul 140).sub ((h.pow 4).const_mul 420)).add
      ((h.pow 5).const_mul 420)).sub ((h.pow 6).const_mul 140)).congr_deriv
    simp only [poly]
    ring
  · apply (((((h.pow 2).const_mul 420).sub ((h.pow 3).const_mul 1680)).add
      ((h.pow 4).const_mul 2100)).sub ((h.pow 5).const_mul 840)).congr_deriv
    simp only [poly]
    ring
  · apply ((((h.const_mul 840).sub ((h.pow 2).const_mul 5040)).add
      ((h.pow 3).const_mul 8400)).sub ((h.pow 4).const_mul 4200)).congr_deriv
    simp only [poly]
    ring
  · unfold poly
    dsimp
    fun_prop

private theorem poly_bound {a r : ℝ} (lo : a ≤ r) (hi : r ≤ a+1) :
    (poly a).Bound r 100000 := by
  have low : 0 ≤ r-a := sub_nonneg.mpr lo
  have up : r-a ≤ 1 := by linarith
  have power (j : ℕ) : 0 ≤ (r-a)^j ∧ (r-a)^j ≤ 1 :=
    ⟨pow_nonneg low _,pow_le_one₀ low up⟩
  constructor <;> simp only [poly,abs_le]
  · constructor <;> linarith only [power 4,power 5,power 6,power 7]
  · constructor <;> linarith only [power 3,power 4,power 5,power 6]
  · constructor <;> linarith only [power 2,power 3,power 4,power 5]
  · constructor <;> linarith only [low,up,power 2,power 3,power 4]
  · constructor <;> linarith only [low,up,power 2,power 3]

def step (f : Jet4) (a : ℝ) := product (poly a) f

theorem step_smooth {f : Jet4} {r : ℝ} (h : f.Smooth r) (a : ℝ) :
    (f.step a).Smooth r :=
  product_smooth (poly_smooth a r) h

theorem step_bound {f : Jet4} {r b a : ℝ} (h : f.Bound r b) (lo : a ≤ r)
    (hi : r ≤ a+1) : (f.step a).Bound r (10000000*b) :=
  product_bound (poly_bound lo hi) h

theorem step_left (f : Jet4) (a : ℝ) :
    (f.step a).v a = 0 ∧ (f.step a).d a = 0 ∧ (f.step a).e a = 0 ∧ (f.step a).g a = 0 := by
  norm_num [step,product,poly]

theorem step_right (f : Jet4) (a : ℝ) :
    (f.step a).v (a+1) = f.v (a+1) ∧ (f.step a).d (a+1) = f.d (a+1) ∧
    (f.step a).e (a+1) = f.e (a+1) ∧ (f.step a).g (a+1) = f.g (a+1) := by
  norm_num [step,product,poly]

theorem step_val (f : Jet4) {a r : ℝ} (lo : a ≤ r) (hi : r ≤ a+1) :
    (f.step a).v r = ramp (r-a) * f.v r := by
  rcases lo.eq_or_lt with eq | low
  · subst r
    rw [(step_left f a).1,sub_self,ramp_zero le_rfl,zero_mul]
  rcases hi.eq_or_lt with eq | high
  · subst r
    rw [(step_right f a).1,ramp_one (by linarith : 1 ≤ a+1-a),one_mul]
  rw [ramp,ite_eq_right (by linarith : ¬ r-a ≤ 0),ite_eq_right (by linarith : ¬ 1 ≤ r-a)]
  rfl

end Thomson.Email.Jet4
