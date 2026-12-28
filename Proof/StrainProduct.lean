module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Conditional product bound from the proposed shell comparison.
Use W = A h (1 + h S), ensuring L h ≤ W ≤ A (h + η²). -/
noncomputable section
namespace StrainProduct

/-- Scalar input from the metric comparison. -/
def Estimate (h η S c L w : ℝ) : Prop :=
  ∀ W : ℝ, L*h ≤ W → W ≤ w →
    c ≤ h^2*(1+S)/W + W^3 + (η^2+h^4)*W/h

variable {h η S c L w A : ℝ}

private theorem first (hp : 0 < h) (hs : h ≤ 1) (sp : 0 ≤ S)
    (cp : 0 < c) (ap : 0 < A) (big : 4/c ≤ A) :
    h^2*(1+S)/(A*(h+h^2*S)) ≤ c/4 := by
  have one : 4 ≤ A*c := (div_le_iff₀ cp).mp big
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_of_le_one_right hp.le hs,
    mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ h+h^2*S)]

private theorem third (hp : 0 < h) (hs : h ≤ 1) (ap : 0 < A)
    (control : h^2*S ≤ η^2)
    (small : A*(η^2+h^4+h^2*η^2) ≤ c/4) :
    (η^2+h^4)*(A*(h+h^2*S))/h ≤ c/4 + A*(h*η^2*S) := by
  have rem : h^5*S ≤ h^2*η^2 := by
    have up := mul_le_mul_of_nonneg_left control (pow_nonneg hp.le 3)
    have down := mul_le_of_le_one_right (show 0 ≤ h^2*η^2 by positivity) hs
    linarith only [up,down]
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right small hp.le,
    mul_le_mul_of_nonneg_left rem (mul_nonneg ap.le hp.le)]

/-- Exact scalar implication at fixed parameters. -/
theorem product (hp : 0 < h) (hs : h ≤ 1) (_ep : 0 ≤ η) (sp : 0 ≤ S)
    (control : h^2*S ≤ η^2) (cp : 0 < c) (lp : 0 < L) (_wp : 0 < w)
    (large : L ≤ A) (big : 4/c ≤ A)
    (width : A*(h+η^2) ≤ w)
    (cube : (A*(h+η^2))^3 ≤ c/4)
    (small : A*(η^2+h^4+h^2*η^2) ≤ c/4)
    (estimate : Estimate h η S c L w) :
    c/(4*A) ≤ h*η^2*S ∧ c/(4*A)*h ≤ η^4 := by
  have ap := lp.trans_le large
  have low : L*h ≤ A*(h+h^2*S) := by
    linarith only [mul_le_mul_of_nonneg_right large hp.le,
      show 0 ≤ A*h^2*S by positivity]
  have upper : A*(h+h^2*S) ≤ A*(h+η^2) :=
    mul_le_mul_of_nonneg_left (by linarith only [control]) ap.le
  have cost := estimate _ low (upper.trans width)
  have second := (pow_le_pow_left₀ (by positivity) upper 3).trans cube
  have bound : c/(4*A) ≤ h*η^2*S := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [cost, second, first hp hs sp cp ap big, third hp hs ap control small]
  exact ⟨bound, by linarith only [mul_le_mul_of_nonneg_right bound hp.le,
    mul_le_mul_of_nonneg_left control (sq_nonneg η)]⟩

/-- Linear inequalities on the threshold suffice for all three restrictions. -/
private theorem small_bounds {δ : ℝ} (hp : 0 < h) (ep : 0 ≤ η) (ap : 0 < A)
    (hd : h ≤ δ) (ed : η ≤ δ) (d1 : δ ≤ 1)
    (dw : δ ≤ w/(2*A)) (da : δ ≤ 1/(2*A)) (dc : δ ≤ c/(12*A)) :
    A*(h+η^2) ≤ w ∧ (A*(h+η^2))^3 ≤ c/4 ∧ A*(η^2+h^4+h^2*η^2) ≤ c/4 := by
  have hs := hd.trans d1
  have es := ed.trans d1
  have hh : h^2 ≤ h := by nlinarith only [hp,hs]
  have ee : η^2 ≤ η := by nlinarith only [ep,es]
  have ff : h^4 ≤ h := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2, hh]
  have prod := mul_le_of_le_one_left (sq_nonneg η) (hh.trans hs)
  have twice : A*(h+η^2) ≤ 2*A*δ := by
    linarith only [mul_le_mul_of_nonneg_left hd ap.le,
      mul_le_mul_of_nonneg_left (ee.trans ed) ap.le]
  rw [le_div_iff₀ (by positivity)] at dw da dc
  have first' : A*(h+η^2) ≤ w := by linarith only [twice,dw]
  have aux : A*(h+η^2) ≤ 1 := by linarith only [twice,da]
  have pn : 0 ≤ A*(h+η^2) := by positivity
  have sq : (A*(h+η^2))^2 ≤ A*(h+η^2) := by nlinarith only [pn,aux]
  have cube : (A*(h+η^2))^3 ≤ c/4 := by
    linarith only [mul_le_mul_of_nonneg_right sq pn, sq, twice, dc,
      mul_nonneg ap.le (ep.trans ed)]
  have last : η^2+h^4+h^2*η^2 ≤ 3*δ := by
    linarith only [hd,ed,ee,ff,prod]
  exact ⟨first',cube, by linarith only [mul_le_mul_of_nonneg_left last ap.le, dc]⟩

/-- Uniform constants for all small h and η, including η = 0. -/
theorem uniform (cp : 0 < c) (lp : 0 < L) (wp : 0 < w) :
    ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧
      ∀ h η S : ℝ, 0 < h → h ≤ δ → 0 ≤ η → η ≤ δ → 0 ≤ S →
        h^2*S ≤ η^2 → Estimate h η S c L w →
        κ ≤ h*η^2*S ∧ κ*h ≤ η^4 := by
  let A := max L (4/c)
  have large : L ≤ A := le_max_left _ _
  have big : 4/c ≤ A := le_max_right _ _
  have ap := lp.trans_le large
  let δ := min 1 (min (w/(2*A)) (min (1/(2*A)) (c/(12*A))))
  have dp : 0 < δ := by unfold δ; positivity
  have d1 : δ ≤ 1 := min_le_left _ _
  have drest : δ ≤ min (w/(2*A)) (min (1/(2*A)) (c/(12*A))) := min_le_right _ _
  have dw := drest.trans (min_le_left _ _)
  have da := drest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dc := drest.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c/(4*A), δ, by positivity, dp, ?_⟩
  intro h η S hp hd ep ed sp control estimate
  obtain ⟨width,cube,small⟩ := small_bounds hp ep ap hd ed d1 dw da dc
  exact product hp (hd.trans d1) ep sp control cp lp wp large big width cube small estimate

end StrainProduct
