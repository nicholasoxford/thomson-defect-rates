module

public import CircleArea
public import Arc
public import Energy

@[expose] public section

noncomputable section
namespace Thomson.CircleSix
open Real Kernel RoundCenter
variable {n : ℕ} {W : ℝ → ℝ} {T q c : ℝ} {L : ℕ} {x : Config n}

def Gap (n : ℕ) (W : ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 63/10 →
    q * (2*arcsin (h n*t/2) / h n - LocalGap.spacing)^2 ≤ W t

private theorem arc_charge {a d σ t w : ℝ}
    (hp : 0 < t) (hs : t ≤ 1) (hl : t ≤ σ)
    (pos : 0 < q) (nn : 0 ≤ w) (upper : d ≤ 63/10*t)
    (nd : 0 ≤ d) (arc : d ≤ a ∧ a ≤ d + d^3 / 3)
    (gap : q*(a/t - σ/t)^2 ≤ w) :
    (d-σ)^2 ≤ (2/q*w + 20000*t^2)*σ^2 := by
  have pair := mul_le_mul_of_nonneg_right ((le_div_iff₀ pos).mpr
    (show (a/t - σ/t)^2*q ≤ w by linarith only [gap])) (sq_nonneg t)
  rw [← mul_pow,sub_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at pair
  have cost : (a-σ)^2 ≤ (w/q)*σ^2 :=
    pair.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 2) (by positivity))

  have b : a-d ≤ 100*t^3 := by
    linarith only [arc.2,pow_le_pow_left₀ nd upper 3,show 0 ≤ t^3 by positivity]
  have loss : (a-d)^2 ≤ (100*(t*σ))^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr arc.1)
    have ht : t^2 ≤ σ := (show t^2 ≤ t by nlinarith).trans hl
    linarith only [b,mul_le_mul_of_nonneg_left ht hp.le]
  rw [show 2/q*w = 2*(w/q) by ring]
  linarith only [cost,loss,sq_nonneg ((a-σ)+(a-d))]

def row (x : Config n) (W : ℝ → ℝ) (q : ℝ) (i : Fin n) :=
  2/q*(∑ j, residual x W i j) + 20000*(h n)^2

theorem gap_row (e : Expansion x W T c L) (hx : Feasible x)
    (hq : 0 < q) (g : Gap n W q) : RowBound x (row x W q) := by
  have nn (i : Fin n) : 0 ≤ ∑ j, residual x W i j :=
    Finset.sum_nonneg (fun j _ => e.nonneg hx i j)
  constructor
  · intro i
    unfold row
    exact add_nonneg (mul_nonneg (by positivity) (nn i)) (by positivity)
  intro i j hit
  obtain ⟨ne,near⟩ := mem.mp hit
  have hn := h_pos i.pos
  have up : h n ≤ 1 := by
    have ns : (1:ℝ) ≤ n := by exact_mod_cast i.pos
    have sq : h n ^ 2 ≤ 1 := by
      linarith only [Trade.scale_eq i.pos,mul_le_mul_of_nonneg_left ns (sq_nonneg (h n))]
    nlinarith
  obtain ⟨lo,hi⟩ := scale_bounds (n := n)
  have dpos := dist_pos.mpr (hx.1.ne ne.symm)
  have far : dist (x i) (x j) ≤ 63/10*h n := by linarith only [near,hi,hn]
  apply arc_charge hn up (by linarith only [hn,lo]) hq (nn i) far dpos.le
    (arc_cubic (hx.2 i) (hx.2 j))
  have gap := g _ (div_pos dpos hn) ((div_le_iff₀ hn).mpr far)
  rw [mul_div_cancel₀ _ hn.ne'] at gap
  have sum := Finset.single_le_sum (f := residual x W i)
    (fun k _ => e.nonneg hx i k) (Finset.mem_univ j)
  rw [Kernel.residual,ite_eq_right ne.symm] at sum
  rw [show spacing n / h n = LocalGap.spacing from mul_div_cancel_right₀ _ hn.ne']
  exact gap.trans sum


theorem row_sum (e : Expansion x W T c L) (hx : Feasible x)
    (hq : 0 < q) (hn : 0 < n) :
    ∑ i, row x W q i ≤ (2/q+40000)*A x T := by
  unfold row
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have bound : (∑ i, ∑ j, Kernel.residual x W i j) ≤ A x T :=
    (e.pairBudget hn).trans (by linarith)
  linarith only [Trade.scale_eq hn, e.A_lower hx hn,
    mul_le_mul_of_nonneg_left bound (show 0 ≤ 2/q by positivity)]

def coefficient (q c : ℝ) := 126*(2/q+40000) + (450000/c)/8000

theorem penalty (x : Ground n) (hn : 0 < n) (small : spacing n ≤ 1/100)
    (e : Expansion x.val W T c L) (hq : 0 < q) (g : Gap n W q)
    (area : (n:ℝ)*round.real (holes x.val) ≤ 450000/c*A x.val T) :
    Trade.cost n x ≤ coefficient q c * (1 + h n * Trade.remainder T n x) := by
  change Trade.cost n x ≤ coefficient q c * A x.val T
  unfold coefficient
  linarith only [area,cost_area x hn small (gap_row e x.property.1 hq g),
    row_sum e x.property.1 hq hn]

end Thomson.CircleSix
