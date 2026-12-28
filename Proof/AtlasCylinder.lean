module

public import CellKernel

@[expose] public section

/-! # Area and strain in a longitude-height chart

In coordinates of longitude x and height y the round metric has
coefficients p and 1/p with p = 1-y². Use x=P_y, v=P_u and write
a=P_uy, b=P_uu and c=P_yy. Two scalar residuals measure the distortion.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

def resE (p a b : ℝ) := p*a^2 - (1+b^2)
def resF (p b c : ℝ) := p*c - b

def metric (p a b c : ℝ) : Strain :=
  ⟨((p*(a^2-b*c))^2+b^2)/(p*a^2)-1,
   ((p*(a^2-b*c))*(p*c)-b)/(p*a^2),
   ((p*c)^2+1)/(p*a^2)-1⟩

def dx (a b c : ℝ) (z : Vec) := ((a^2-b*c)*z.1+c*z.2)/a
def dy (a b : ℝ) (z : Vec) := (z.2-b*z.1)/a

variable {p a b c ε : ℝ}

theorem area (ha : 0 < a) (z w : Vec) :
    dx a b c z * dy a b w - dx a b c w * dy a b z = z.1*w.2 - z.2*w.1 := by
  unfold dx dy
  field_simp
  ring

theorem length (hp : 0 < p) (ha : 0 < a) (z : Vec) :
    p*(dx a b c z)^2 + (dy a b z)^2/p = quad (metric p a b c) z := by
  simp only [dx,dy,quad,metric]
  field_simp
  ring

theorem determinant (hp : 0 < p) (ha : 0 < a) (b c : ℝ) :
    (metric p a b c).det = 1 := by
  simp only [Strain.det,metric]
  field_simp
  ring

theorem trace (hp : 0 < p) (ha : 0 < a) (b c : ℝ) :
    (metric p a b c).tr =
      ((resE p a b - b * resF p b c)^2 + (resF p b c)^2)/(p*a^2) := by
  simp only [Strain.tr,metric,resE,resF]
  field_simp
  ring


theorem trace_bound (hp : 0 < p) (ha : 0 < a) (hb : |b| ≤ 1)
    (he : |resE p a b| ≤ ε) (hf : |resF p b c| ≤ ε) (hε : ε ≤ 1/2) :
    0 ≤ (metric p a b c).tr ∧ (metric p a b c).tr ≤ 10 * ε^2 := by
  rw [trace hp ha]
  have pe := (abs_nonneg _).trans he
  have base : 1/2 ≤ p*a^2 := by
    have h := (abs_le.mp he).1
    unfold resE at h
    linarith only [h,hε,sq_nonneg b]
  have h : |resE p a b - b * resF p b c| ≤ 2*ε := by
    apply (abs_sub _ _).trans
    rw [abs_mul,two_mul]
    exact add_le_add he ((mul_le_of_le_one_left (abs_nonneg _) hb).trans hf)
  have sq (x y : ℝ) (le : |x| ≤ y) : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) le 2
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [sq _ _ h,sq _ _ hf,mul_le_mul_of_nonneg_left base (sq_nonneg ε)]

theorem strain (hp : 0 < p) (ha : 0 < a) (hb : |b| ≤ 1)
    (he : |resE p a b| ≤ ε) (hf : |resF p b c| ≤ ε) (hε : ε ≤ 1/2) :
    (metric p a b c).norm2 ≤ 45 * ε^2 := by
  obtain ⟨nn,bd⟩ := trace_bound hp ha hb he hf hε
  have pe := (abs_nonneg _).trans he
  have top : (metric p a b c).tr ≤ 5/2 := by
    linarith only [bd,pow_le_pow_left₀ pe hε 2]
  have identity (g : Strain) (hg : g.det = 1) : g.norm2 = g.tr^2 + 2*g.tr := by
    unfold Strain.norm2 Strain.tr
    unfold Strain.det at hg
    linarith only [hg]
  rw [identity _ (determinant hp ha b c)]
  linarith only [bd,mul_le_mul_of_nonneg_left top nn]

end Thomson.Competitor.Cylinder

