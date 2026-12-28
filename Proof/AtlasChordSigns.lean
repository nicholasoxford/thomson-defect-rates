module

public import AtlasChord

@[expose] public section

/-! # Uniform bounds and both choices of increment at a join -/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

theorem Jet.Range.third_bounds {j : Jet} (h : j.Range) :
    |j.l| ≤ 300 ∧ |j.m| ≤ 300 ∧ |j.n| ≤ 300 ∧ |j.o| ≤ 300 := by
  obtain ⟨hz,_,ha,hc⟩ := h.bounds
  have hb := h.b
  have hp := j.pos
  have hp' := h.p
  refine ⟨?_,?_,?_,?_⟩
  · rw [Jet.l,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+j.b^2),← sq_abs j.b]
    calc
      _ ≤ 1*5*(1+(1/2:ℝ)^2) := by gcongr
      _ ≤ _ := by norm_num
  · rw [Jet.m,abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ 1*(1/2:ℝ)*5^2 := by gcongr
      _ ≤ _ := by norm_num
  · rw [Jet.n,abs_mul,abs_pow]
    calc
      _ ≤ (1:ℝ)*5^3 := by gcongr
      _ ≤ _ := by norm_num
  · rw [Jet.o,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ j.a^2+2/j.p),← sq_abs j.a]
    calc
      _ ≤ 1*5*((5:ℝ)^2+2/(1/10)) := by gcongr
      _ ≤ _ := by norm_num

theorem Jet.Range.third {j : Jet} (h : j.Range) {r s : ℝ} (hr : |r| ≤ 12) (hs : |s| ≤ 1) :
    |j.third r s| ≤ 660000 := by
  obtain ⟨hl,hm,hn,ho⟩ := h.third_bounds
  unfold Jet.third
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
  calc
    _ ≤ (300:ℝ)*12^3+3*300*12^2*1+3*300*12*1^2+300*1^3 := by gcongr
    _ ≤ _ := by norm_num

namespace Chord

def size : ℝ := 6*(250000+32)

structure Conditions (e : Chord) (h : ℝ) : Prop where
  first : e.first.Range
  second : e.second.Range
  pos : 0 < e.w
  width : e.w^2 ≤ 4*h
  A : 1/2 ≤ e.a
  top : e.a ≤ 6
  B : |e.b| ≤ 1
  orient : (1/6 ≤ e.r ∧ e.r ≤ 2 ∧ e.s = 0) ∨ (|e.r| ≤ 12 ∧ e.s = 1)

variable {e : Chord} {h : ℝ}

theorem Conditions.secant (c : e.Conditions h) : |e.r| ≤ 12 ∧ |e.s| ≤ 1 := by
  rcases c.orient with ⟨lo,hi,eq⟩|⟨hr,eq⟩
  · rw [eq,abs_zero,abs_le]
    constructor
    · constructor <;> linarith only [lo,hi]
    · norm_num
  · exact ⟨hr,by rw [eq,abs_one]⟩

theorem Conditions.residual (c : e.Conditions h) : |e.residual| ≤ 250000*h := by
  obtain ⟨hr,hs⟩ := c.secant
  have diff := (abs_sub _ _).trans (add_le_add (c.first.third hr hs) (c.second.third hr hs))
  rw [Chord.residual,abs_mul,abs_of_nonneg (by positivity : 0 ≤ e.w^2/24)]
  have upper : e.w^2/24 ≤ 4*h/24 := by linarith only [c.width]
  have hp : 0 ≤ h := by linarith only [c.width,sq_nonneg e.w]
  exact (mul_le_mul upper diff (abs_nonneg _) (by positivity)).trans (by linarith only [hp])


theorem Conditions.control (c : e.Conditions h) :
    |e.coeff| ≤ 18 ∧ |e.quadratic| ≤ 2000 := by
  obtain ⟨hr,hs⟩ := c.secant
  have hb := c.B
  have ha : |e.a| ≤ 6 := (abs_of_pos (by linarith only [c.A] : 0 < e.a)).le.trans c.top
  obtain ⟨hl,hm,_⟩ := c.first.third_bounds
  constructor
  · rw [coeff]
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_mul,abs_mul]
    calc
      _ ≤ (12:ℝ)*1+1*6 := by gcongr
      _ ≤ _ := by norm_num
  · rw [quadratic,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (12:ℝ)*300+1*300 := by gcongr
      _ ≤ _ := by norm_num

def direction (e : Chord) : Vec := if e.s=0 then (0,1) else (-1,-e.b)

theorem Conditions.direction_gain (c : e.Conditions h) :
    |e.direction.1| ≤ 1 ∧ |e.direction.2| ≤ 1 ∧
    1/6 ≤ e.r*e.direction.2 + e.coeff*e.direction.1 := by
  rcases c.orient with ⟨lo,_,eq⟩|⟨_,eq⟩
  · simpa [direction,eq] using lo
  · have hh := c.A
    have b := c.B
    simp only [direction,eq,one_ne_zero,↓reduceIte,abs_neg,abs_one,le_refl,true_and]
    refine ⟨b,?_⟩
    rw [coeff,eq]
    linarith only [hh]

def aim (e : Chord) (h : ℝ) (up : Bool) :=
  target e.τ e.direction (if up then size*h else -(size*h))

theorem Conditions.signs (c : e.Conditions h) (hh : 0 < h)
    (small : 2000*(1+size)^2*h ≤ 1) :
    (∀ i, Rounded h (e.aim h true) i → e.w*h ≤ e.diff (h • node i)) ∧
    (∀ i, Rounded h (e.aim h false) i → e.diff (h • node i) ≤ -(e.w*h)) := by
  have g := c.direction_gain
  have res := usable (τ := e.τ) hh c.residual (show size = 6*(250000+32) by rfl)
    (by unfold size; positivity) g.1 g.2.2 c.secant.1 c.control.1 c.control.2 small
  constructor
  · intro i rnd
    rw [reduced]
    exact mul_le_mul_of_nonneg_left (res.1 i rnd) c.pos.le
  · intro i rnd
    rw [reduced,← mul_neg]
    exact mul_le_mul_of_nonneg_left (res.2 i rnd) c.pos.le

end Chord
end Thomson.Competitor.Cylinder

