module

public import StrainProduct

@[expose] public section

/-!
# Dyadic summation for the defect–strain comparison

The geometry enters through the three inequalities in Shell. All sums,
squaring estimates, constants and the passage to arbitrary widths in
the halved interval are proved here. No mesh or analytic bound is assumed
as a global fact.
-/
noncomputable section
namespace StrainProduct
open Real

def radius (z : ℝ) (i : ℕ) := (2:ℝ)^i * z

def X (z : ℝ) (j : ℕ) (U : ℕ → ℝ) (V : ℝ) :=
  (∑ i ∈ Finset.range j, U i / √(radius z i)) + V / √(radius z j)

/-- Inner estimates at scales i < j, the bulk estimate at j, and the
lower bound from the averaged connection mismatch. The data may change
when the terminal radius changes. -/
def Shell (h η S K c₀ C₀ z : ℝ) (j : ℕ) : Prop :=
  ∃ (U : ℕ → ℝ) (V : ℝ),
    (∀ i < j, U i ≤ C₀*((η+h^2)*√K*radius z i + radius z i^2)) ∧
    V ≤ C₀*(h^2+h*√S+radius z j^2) ∧
    c₀ ≤ X z j U V

/-- The effective constant before dyadic rounding. -/
def coefficient (c₀ C₀ M : ℝ) := c₀^2/(27*C₀^2*(1+2*M))

variable {h η S K M c₀ C₀ z W w L : ℝ} {j : ℕ}

theorem coefficient_pos (cp : 0 < c₀) (Cp : 0 < C₀) (mp : 0 ≤ M) :
    0 < coefficient c₀ C₀ M := by unfold coefficient; positivity

/-- This converts a quadratic bound from the linear and nonlinear
connection terms into the positive lower bound used in Shell. -/
theorem quadratic {D y : ℝ} (dp : 0 < D) (yp : 0 ≤ y) (est : 1 ≤ D * (y+y^2)) :
    min 1 (1/(2*D)) ≤ y := by
  rcases le_total 1 y with h | h
  · exact (min_le_left _ _).trans h
  apply le_trans (min_le_right _ _)
  rw [div_le_iff₀ (by positivity)]
  linarith only [est, mul_le_mul_of_nonneg_left (mul_le_of_le_one_right yp h) dp.le]

private theorem rad_pos (zp : 0 < z) (i : ℕ) : 0 < radius z i := by
  unfold radius
  positivity

private theorem rad_succ (z : ℝ) (i : ℕ) :
    radius z (i+1) = 2*radius z i := by
  rw [radius, radius, pow_succ]
  ring

/-- One geometric majorant for both powers 1/2 and 3/2. -/
theorem geometric {d : ℝ} (dp : 0 ≤ d) (zp : 0 < z) (j : ℕ) :
    (∑ i ∈ Finset.range j, (d+radius z i)*√(radius z i)) ≤
      3*(d+radius z j)*√(radius z j) := by
  induction j with
  | zero =>
    rw [Finset.sum_range_zero]
    have pos := rad_pos zp 0
    positivity
  | succ j ih =>
    have rp := rad_pos zp j
    have g : 4*√(radius z j) ≤ 3*√(2*radius z j) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,sq_sqrt rp.le,sq_sqrt (by positivity : 0 ≤ 2*radius z j)]
      linarith only [rp]
    rw [Finset.sum_range_succ,rad_succ]
    have step := mul_le_mul (show d+radius z j ≤ d+2*radius z j by linarith only [rp])
      g (by positivity) (by positivity)
    linarith only [ih,step]

private theorem inner_sum {d : ℝ} {U : ℕ → ℝ}
    (dp : 0 ≤ d) (zp : 0 < z) (Cp : 0 < C₀)
    (bound : ∀ i < j, U i ≤ C₀*(d*radius z i + radius z i^2)) :
    (∑ i ∈ Finset.range j, U i / √(radius z i)) ≤
      C₀*(3*(d+radius z j)*√(radius z j)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric dp zp j) Cp.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have rp := rad_pos zp i
  rw [div_le_iff₀ (by positivity), mul_assoc C₀, mul_assoc (d+radius z i),
    mul_self_sqrt rp.le]
  linarith only [bound i (Finset.mem_range.mp hi)]

/-- The four summands have weights 1,1,4,3 with squared norm 27. -/
private theorem four (a b d e : ℝ) :
    (a+b+4*d+3*e)^2 ≤ 27*(a^2+b^2+d^2+e^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (4*a-d),sq_nonneg (3*a-e),
    sq_nonneg (4*b-d),sq_nonneg (3*b-e),sq_nonneg (3*d-4*e)]

private theorem square_terms (hp : 0 < h) (hs : h ≤ 1) (sp : 0 ≤ S)
    (kp : 0 ≤ K) (km : K ≤ M/h) (wp : 0 < W) :
    (h^2/√W)^2 + (h*√S/√W)^2 + (W*√W)^2 + ((η+h^2)*√K*√W)^2 ≤
      (1+2*M)*(h^2*(1+S)/W + W^3 + (η^2+h^4)*W/h) := by
  have m : 0 ≤ M := (mul_nonneg kp hp.le).trans ((le_div_iff₀ hp).mp km)
  have bulk : (h^2/√W)^2 + (h*√S/√W)^2 ≤ h^2*(1+S)/W := by
    rw [div_pow, div_pow, mul_pow, sq_sqrt sp, sq_sqrt wp.le, ← add_div]
    apply div_le_div_of_nonneg_right _ wp.le
    linarith only [pow_le_pow_left₀ (sq_nonneg _) (show h^2 ≤ h by nlinarith only [hp,hs]) 2]
  have surface : (W*√W)^2 = W^3 := by
    rw [mul_pow,sq_sqrt wp.le]
    ring
  have shell : ((η+h^2)*√K*√W)^2 ≤ 2*M*((η^2+h^4)*W/h) := by
    rw [mul_pow, mul_pow, sq_sqrt kp, sq_sqrt wp.le]
    have cost : (η+h^2)^2 ≤ 2*(η^2+h^4) := by linarith only [sq_nonneg (η-h^2)]
    have aux := mul_le_mul_of_nonneg_right (mul_le_mul cost km kp (by positivity)) wp.le
    exact aux.trans_eq (by ring)
  linarith only [bulk,surface,shell,show 0 ≤ M*(h^2*(1+S)/W+W^3) by positivity,
    show 0 ≤ (η^2+h^4)*W/h by positivity]

/-- A single shell estimate implies (3) at its terminal radius.
The constant does not depend on either the initial radius or shell count. -/
theorem sum_bound (hp : 0 < h) (hs : h ≤ 1) (ep : 0 ≤ η) (sp : 0 ≤ S)
    (kp : 0 ≤ K) (km : K ≤ M/h) (cp : 0 < c₀) (Cp : 0 < C₀)
    (zp : 0 < z) (shell : Shell h η S K c₀ C₀ z j) :
    coefficient c₀ C₀ M ≤
      h^2*(1+S)/radius z j + radius z j^3 + (η^2+h^4)*radius z j/h := by
  obtain ⟨U,V,inner,bulk,lower⟩ := shell
  let W := radius z j
  have wp : 0 < W := rad_pos zp j
  have mp := (mul_nonneg kp hp.le).trans ((le_div_iff₀ hp).mp km)
  have havg := inner_sum (by positivity : 0 ≤ (η+h^2)*√K) zp Cp inner
  have hbulk := div_le_div_of_nonneg_right bulk (sqrt_nonneg W)
  have root : W^2/√W = W*√W := by
    rw [div_eq_iff (sqrt_pos.mpr wp).ne', mul_assoc, mul_self_sqrt wp.le, sq]
  let cost := h^2/√W + h*√S/√W + 4*(W*√W) + 3*((η+h^2)*√K*√W)
  have upper : c₀ ≤ C₀*cost := by
    have hh := lower.trans (add_le_add havg hbulk)
    change c₀ ≤ C₀*(3*((η+h^2)*√K+W)*√W) + C₀*(h^2+h*√S+W^2)/√W at hh
    rw [mul_div_assoc, add_div, add_div, root] at hh
    unfold cost
    linarith only [hh]
  have square : c₀^2 ≤ C₀^2*cost^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ cp.le upper 2
  have cs := four (h^2/√W) (h*√S/√W) (W*√W) ((η+h^2)*√K*√W)
  have raw := cs.trans (mul_le_mul_of_nonneg_left (square_terms hp hs sp kp km wp) (by norm_num))
  unfold coefficient
  rw [div_le_iff₀ (by positivity)]
  exact (square.trans (mul_le_mul_of_nonneg_left raw (sq_nonneg C₀))).trans_eq (by
    unfold W
    ring)

/-- Charge the display at W to a requested scale y in [W/2,W].
The cubic term determines the factor eight. -/
theorem round_down {y c : ℝ} (hp : 0 < h) (sp : 0 ≤ S) (yp : 0 < y)
    (lo : y ≤ W) (hi : W ≤ 2*y)
    (cost : c ≤ h^2*(1+S)/W + W^3 + (η^2+h^4)*W/h) :
    c/8 ≤ h^2*(1+S)/y + y^3 + (η^2+h^4)*y/h := by
  have wp := yp.trans_le lo
  have first := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ h^2*(1+S)) yp lo
  have second := pow_le_pow_left₀ wp.le hi 3
  have third := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ η^2+h^4)) hp.le
  rw [mul_left_comm, mul_div_assoc (2:ℝ)] at third
  linarith only [cost, first, second, third, show 0 ≤ h^2*(1+S)/y by positivity,
    show 0 ≤ (η^2+h^4)*y/h by positivity]

/-- Round a requested size up to a dyadic radius. -/
theorem next_radius {y : ℝ} (zp : 0 < z) (zy : z ≤ y) :
    ∃ j, y ≤ radius z j ∧ radius z j < 2*y := by
  have ratio : 1 ≤ y/z := (one_le_div zp).mpr zy
  obtain ⟨i, l, u⟩ := exists_nat_pow_near ratio (show (1:ℝ) < 2 by norm_num)
  have low : radius z i ≤ y := (le_div_iff₀ zp).mp l
  have high : y < radius z (i+1) := (div_lt_iff₀ zp).mp u
  rcases low.eq_or_lt with eq | lt
  · exact ⟨i,eq.ge, by linarith only [eq, zp.trans_le zy]⟩
  exact ⟨i+1,high.le, by rw [rad_succ]; linarith only [lt]⟩

/-- From dyadic estimates up to 2w to all widths in [Lh,w]. -/
theorem estimate_of_shells (hp : 0 < h) (hs : h ≤ 1) (ep : 0 ≤ η) (sp : 0 ≤ S)
    (kp : 0 ≤ K) (km : K ≤ M/h) (cp : 0 < c₀) (Cp : 0 < C₀) (lp : 0 < L)
    (shells : ∀ j, radius (L*h) j < 2*w → Shell h η S K c₀ C₀ (L*h) j) :
    Estimate h η S (coefficient c₀ C₀ M/8) L w := by
  intro y low high
  have zp := mul_pos lp hp
  obtain ⟨j, lo, hi⟩ := next_radius zp low
  have shell := shells j (by linarith only [hi,high])
  exact round_down hp sp (zp.trans_le low) lo hi.le
    (sum_bound hp hs ep sp kp km cp Cp zp shell)


/-- Combined with the width choice in StrainProduct.uniform, this gives
both final scalar consequences without a continuous-width hypothesis. -/
theorem uniform_of_shells (mp : 0 ≤ M) (cp : 0 < c₀) (Cp : 0 < C₀)
    (lp : 0 < L) (wp : 0 < w) :
    ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧
      ∀ h η S K : ℝ, 0 < h → h ≤ δ → 0 ≤ η → η ≤ δ → 0 ≤ S →
        h^2*S ≤ η^2 → 0 ≤ K → K ≤ M/h →
        (∀ j, radius (L*h) j < 2*w → Shell h η S K c₀ C₀ (L*h) j) →
        κ ≤ h*η^2*S ∧ κ*h ≤ η^4 := by
  have pos := coefficient_pos cp Cp mp
  obtain ⟨κ,δ,kp,dp,derive⟩ :=
    uniform (by positivity : 0 < coefficient c₀ C₀ M/8) lp wp
  refine ⟨κ,min δ 1,kp,by positivity,?_⟩
  intro h η S K hp hd ep ed sp control kp km shells
  have hs := hd.trans (min_le_right _ _)
  exact derive h η S hp (hd.trans (min_le_left _ _)) ep (ed.trans (min_le_left _ _)) sp
    control (estimate_of_shells hp hs ep sp kp km cp Cp lp shells)

end StrainProduct
