module

public import AtlasCubic

@[expose] public section

/-! Uniform distortion on the unmodified part of each leaf. -/
noncomputable section
namespace Thomson.Competitor.Cylinder.Jet
open Real

variable {j : Jet} {r x y : ℝ}

structure Range (j : Jet) : Prop where
  p : 1/10 ≤ j.p
  a : 1 ≤ j.a
  b : |j.b| ≤ 1/2

theorem Range.bounds (h : j.Range) :
    |j.z| ≤ 1 ∧ |j.p| ≤ 1 ∧ |j.a| ≤ 5 ∧ |j.c| ≤ 5 := by
  have hp := j.pos
  have hz : |j.z| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [j.hp,hp]
  refine ⟨hz,by rw [abs_of_pos hp,j.hp]; exact sub_le_self _ (sq_nonneg _),?_,?_⟩
  · rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5),sq_abs]
    have b := pow_le_pow_left₀ (abs_nonneg _) h.b 2
    rw [sq_abs] at b
    linarith only [b,j.ha,mul_le_mul_of_nonneg_right h.p (sq_nonneg j.a)]
  · have e := h.b
    rw [← j.hc,abs_mul,abs_of_pos hp] at e
    linarith only [e,mul_le_mul_of_nonneg_right h.p (abs_nonneg j.c)]

private theorem add_bound {a b : ℝ} (ha : |a| ≤ 300) (hb : |b| ≤ 300)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |a*x+b*y| ≤ 600 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hx (abs_nonneg _) (by norm_num))
    (mul_le_mul hb hy (abs_nonneg _) (by norm_num))).trans (by norm_num)


theorem Range.coefficients (h : j.Range) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |j.da x y| ≤ 600 ∧ |j.db x y| ≤ 600 ∧ |j.dc x y| ≤ 600 := by
  obtain ⟨hz,_,ha,hc⟩ := h.bounds
  have hb := h.b
  have hp := j.pos
  have l' : |j.l| ≤ 300 := by
    rw [l,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+j.b^2),← sq_abs j.b]
    calc
      _ ≤ 1*5*(1+(1/2:ℝ)^2) := by gcongr
      _ ≤ _ := by norm_num
  have m' : |j.m| ≤ 300 := by
    rw [m,abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ 1*(1/2:ℝ)*5^2 := by gcongr
      _ ≤ _ := by norm_num
  have n' : |j.n| ≤ 300 := by
    rw [n,abs_mul,abs_pow]
    calc
      _ ≤ (1:ℝ)*5^3 := by gcongr
      _ ≤ _ := by norm_num
  have o' : |j.o| ≤ 300 := by
    have hp' := h.p
    rw [o,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ j.a^2+2/j.p),← sq_abs j.a]
    calc
      _ ≤ 1*5*((5:ℝ)^2+2/(1/10)) := by gcongr
      _ ≤ _ := by norm_num
  exact ⟨add_bound m' n' hx hy,add_bound l' m' hx hy,add_bound n' o' hx hy⟩


private theorem shift {a b : ℝ} (hr : |r| ≤ 1/10000) (h : |b| ≤ 600) :
    |(a+r*b)-a| ≤ 1/10 := by
  rw [add_sub_cancel_left,abs_mul]
  exact (mul_le_mul hr h (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem Range.shifted (h : j.Range) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hr : |r| ≤ 1/10000) :
    0 < j.P (r*y) ∧ 1/2 ≤ j.A (r*x) (r*y) ∧ |j.A (r*x) (r*y)| ≤ 6 ∧
      |j.B (r*x) (r*y)| ≤ 1 ∧ |j.C (r*x) (r*y)| ≤ 6 := by
  obtain ⟨hz,_,ha,hc⟩ := h.bounds
  obtain ⟨da',db',dc'⟩ := h.coefficients hx hy
  have ap : 0 < j.P (r*y) := by
    have z : |j.z| ≤ 99/100 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 99/100),sq_abs]
      linarith only [h.p,j.hp]
    have small : |j.z+r*y| < 1 := by
      apply lt_of_le_of_lt (abs_add_le _ _)
      rw [abs_mul]
      exact lt_of_le_of_lt (add_le_add z (mul_le_mul hr hy (abs_nonneg _) (by norm_num)))
        (by norm_num)
    have sq := pow_lt_pow_left₀ small (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at sq
    unfold P
    linarith only [sq]
  rw [A,B,C,show j.da (r*x) (r*y) = r*j.da x y by unfold da; ring,
    show j.db (r*x) (r*y) = r*j.db x y by unfold db; ring,
    show j.dc (r*x) (r*y) = r*j.dc x y by unfold dc; ring]
  have sa := abs_le.mp (shift (a := j.a) hr da')
  have sb := abs_le.mp (shift (a := j.b) hr db')
  have sc := abs_le.mp (shift (a := j.c) hr dc')
  refine ⟨ap,?_,abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · linarith only [sa,h.a]
  · constructor <;> linarith only [sa,abs_le.mp ha]
  · constructor <;> linarith only [sb,abs_le.mp h.b]
  · constructor <;> linarith only [sc,abs_le.mp hc]


theorem Range.residuals (h : j.Range) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hr : |r| ≤ 1/10000) :
    |resE (j.P (r*y)) (j.A (r*x) (r*y)) (j.B (r*x) (r*y))| ≤ 10^6*r^2 ∧
    |resF (j.P (r*y)) (j.B (r*x) (r*y)) (j.C (r*x) (r*y))| ≤ 10^6*r^2 := by
  obtain ⟨hz,hp,ha,_⟩ := h.bounds
  obtain ⟨da',db',dc'⟩ := h.coefficients hx hy
  obtain ⟨_,_,a',_,c'⟩ := h.shifted hx hy hr
  rw [remainderE,remainderF,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r),mul_comm ((10:ℝ)^6)]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  · refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have a'' : |j.a+j.A (r*x) (r*y)| ≤ 11 :=
      (abs_add_le _ _).trans ((add_le_add ha a').trans (by norm_num))
    calc
      _ ≤ 1*(600:ℝ)^2+600^2+2*1*1*600*11+1^2*6^2 := by gcongr
      _ ≤ _ := by norm_num
  · refine (abs_sub _ _).trans ?_
    simp only [abs_neg,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2:ℝ)*1*1*600+1^2*6 := by gcongr
      _ ≤ _ := by norm_num


theorem Range.bulk (h : j.Range) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hr : |r| ≤ 1/10000) :
    let g := metric (j.P (r*y)) (j.A (r*x) (r*y)) (j.B (r*x) (r*y)) (j.C (r*x) (r*y))
    g.det = 1 ∧ g.norm2 ≤ 1/16 ∧ g.norm2 ≤ 45*10^12*r^4 := by
  obtain ⟨hp,ha,_,hb,_⟩ := h.shifted hx hy hr
  obtain ⟨he,hf⟩ := h.residuals hx hy hr
  have a' : 0 < j.A (r*x) (r*y) := by linarith
  have small : 10^6*r^2 ≤ 1/100 := by
    have u := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at u
    linarith only [u]
  have bd := strain hp a' hb he hf (small.trans (by norm_num))
  refine ⟨determinant hp a' _ _,bd.trans ?_,bd.trans_eq (by ring)⟩
  linarith only [pow_le_pow_left₀ (by positivity) small 2]

end Thomson.Competitor.Cylinder.Jet

