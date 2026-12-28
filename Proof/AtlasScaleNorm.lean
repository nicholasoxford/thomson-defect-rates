module

public import AtlasPolynomialNorm
public import AtlasBlendProduct
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Scale-aware estimates for polynomials and their differences -/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Chord Planar

structure Control (f : Grid → ℝ) (p : Grid) (A r : ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  bound : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i f p‖ ≤ A/r^i

variable {f g : Grid → ℝ} {p : Grid} {A B h r W : ℝ}

theorem Control.mul (hf : Control f p A r) (hg : Control g p B r) (hr : 0 < r)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : Control (f*g) p (8*A*B) r := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  intro i hi
  refine (product hf.smooth hg.smooth hf.bound hg.bound i hi).trans ?_
  have c : (2:ℝ)^i ≤ 8 := (pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ A*B/r^i)).trans_eq (by ring)

theorem Control.weaken (hf : Control f p A W) (hr : 0 < r) (le : r ≤ W)
    (ha : 0 ≤ A) : Control f p A r := by
  refine ⟨hf.smooth,fun i hi => (hf.bound _ hi).trans ?_⟩
  exact div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_left₀ hr.le le _)

theorem Control.difference (hf : Control f p (A*h*W) W) (hg : Control g p (A*h*W) W)
    (hr : 0 < r) (le : r ≤ W) (ha : 0 ≤ A) (hh : 0 ≤ h)
    (value : |f p - g p| ≤ 2*A*h*r) : Control (f-g) p (2*A*h*r) r := by
  have hw := hr.trans_le le
  refine ⟨hf.smooth.sub hg.smooth,?_⟩
  intro i hi
  rcases i with _ | i
  · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Pi.sub_apply,pow_zero,div_one] using value
  have h₁ : ContDiffAt ℝ (↑(i+1:ℕ)) f p :=
    hf.smooth.contDiffAt.of_le (by exact_mod_cast hi)
  have h₂ : ContDiffAt ℝ (↑(i+1:ℕ)) g p :=
    hg.smooth.contDiffAt.of_le (by exact_mod_cast hi)
  rw [iteratedFDeriv_sub_apply h₁ h₂]
  refine (norm_sub_le _ _).trans ((add_le_add (hf.bound _ hi) (hg.bound _ hi)).trans ?_)
  rw [pow_succ,pow_succ,mul_div_mul_right _ _ hw.ne',mul_div_mul_right _ _ hr.ne']
  rw [←add_div,show A*h+A*h = 2*A*h by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hr.le le _)


def commonCost : ℝ := 10^18
def sideCost : ℝ := 2*10^12

theorem commonCost_pos : 0 < commonCost := by unfold commonCost; positivity

theorem tip_cost : 30*gradientCost sideCost ≤ 2*commonCost := by
  norm_num [gradientCost,midCost,hessianCost,sideCost,commonCost,size]

theorem polynomial_control {e : Chord} {σ : Vec} {z : Grid} {κ : ℝ}
    (good : e.Conditions h) (strip : e.StripBound σ κ h W sideCost)
    (hh : 0 < h) (hw : 0 < W) (sq : W^2 ≤ 4*h)
    (hx : |p.1-z.1| ≤ 100*W) (hy : |p.2-z.2| ≤ 100*W) :
    Control (e.polynomial σ z κ) p (commonCost*h*W) W := by
  refine ⟨by simpa using e.polynomial_smooth σ z κ 3,?_⟩
  intro i hi
  rw [le_div_iff₀ (pow_pos hw i)]
  interval_cases i
  · rw [pow_zero,mul_one,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    have cost : valueCost sideCost ≤ commonCost := by
      norm_num [valueCost,allowance,stepCost,midCost,hessianCost,sideCost,commonCost,size]
    exact (strip.value _ _ hx hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost hh.le) hw.le)
  · rw [pow_one]
    have cost : 2*gradientCost sideCost ≤ commonCost := by
      norm_num [gradientCost,midCost,hessianCost,sideCost,commonCost,size]
    apply mul_le_mul_of_nonneg_right _ hw.le
    exact (strip.first hx hy).trans (mul_le_mul_of_nonneg_right cost hh.le)
  · rw [pow_two,←mul_assoc]
    have cost : 4*hessianCost sideCost ≤ commonCost := by
      norm_num [hessianCost,sideCost,commonCost,size]
    apply mul_le_mul_of_nonneg_right _ hw.le
    exact (strip.second hw hx hy).trans (mul_le_mul_of_nonneg_right cost hh.le)
  · rw [pow_succ,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hw.le
    refine (mul_le_mul (good.third_norm σ z κ p) sq (sq_nonneg _) (by norm_num)).trans ?_
    unfold commonCost
    linarith only [hh]

end Thomson.Competitor.Cylinder.Blend

