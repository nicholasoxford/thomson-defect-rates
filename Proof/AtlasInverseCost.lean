module

public import AtlasPotential

@[expose] public section

/-!
# Quantitative strain of an inverse chart with scalar corrections

The Hessian correction is only assumed to be at most a quarter on the
mixed square. The estimate thus also applies to shallow retained cells.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Planar

private theorem strain_coarse {p a b c ε : ℝ} (hp : 1/20 ≤ p) (ha : 1/4 ≤ a)
    (hb : |b| ≤ 2) (he : |resE p a b| ≤ ε) (hf : |resF p b c| ≤ ε) (top : ε ≤ 7) :
    (metric p a b c).norm2 ≤ 10^9*ε^2 := by
  have hp' : 0 < p := by linarith only [hp]
  have ha' : 0 < a := by linarith only [ha]
  have e := (abs_nonneg _).trans he
  have low : 1/320 ≤ p*a^2 :=
    (by norm_num : (1:ℝ)/320 ≤ 1/20*(1/4)^2).trans
      (mul_le_mul hp (pow_le_pow_left₀ (by norm_num) ha 2) (by norm_num) hp'.le)
  have f : |resE p a b - b*resF p b c| ≤ 3*ε := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add he (mul_le_mul hb hf (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  have sq {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have tr : 0 ≤ (metric p a b c).tr ∧ (metric p a b c).tr ≤ 3200*ε^2 := by
    rw [trace hp' ha']
    refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith only [sq f,sq hf,mul_le_mul_of_nonneg_left low (sq_nonneg ε)]
  have htr : (metric p a b c).tr ≤ 156800 := by
    linarith only [tr.2,pow_le_pow_left₀ e top 2]
  have identity (u : Strain) (hu : u.det = 1) : u.norm2 = u.tr^2 + 2*u.tr := by
    unfold Strain.norm2 Strain.tr
    unfold Strain.det at hu
    linarith only [hu]
  rw [identity _ (determinant hp' ha' _ _)]
  linarith only [tr.2,mul_le_mul_of_nonneg_left htr tr.1,sq_nonneg ε]

private theorem square_error {x d t : ℝ} (hx : |x| ≤ 6) (hd : |d| ≤ 1/4) (ht : |d| ≤ t) :
    |(x+d)^2-x^2| ≤ 13*t := by
  rw [show (x+d)^2-x^2 = (2*x+d)*d by ring,abs_mul]
  refine mul_le_mul ?_ ht (abs_nonneg _) (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hx,hd]

private theorem residual_perturb {p a b c α β γ u t : ℝ} (hp : |p| ≤ 1)
    (ha : |a| ≤ 6) (hb : |b| ≤ 1) (he : |resE p a b| ≤ u) (hf : |resF p b c| ≤ u)
    (da : |α| ≤ t) (db : |β| ≤ t) (dc : |γ| ≤ t) (small : t ≤ 1/4) :
    |resE p (a+α) (b+β)| ≤ u+26*t ∧ |resF p (b+β) (c+γ)| ≤ u+26*t := by
  have nn := (abs_nonneg _).trans da
  constructor
  · rw [show resE p (a+α) (b+β) =
      resE p a b + p*((a+α)^2-a^2) - ((b+β)^2-b^2) by unfold resE; ring]
    have e : |p*((a+α)^2-a^2)| ≤ 13*t := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (square_error ha (da.trans small) da)
    exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add he e))
      (square_error (hb.trans (by norm_num)) (db.trans small) db)).trans_eq (by ring))
  · rw [show resF p (b+β) (c+γ) = resF p b c + p*γ - β by unfold resF; ring]
    have f : |p*γ| ≤ t := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans dc
    exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hf f)) db).trans
      (by linarith only [nn]))

variable {j : Jet} {u r : ℝ} {q : ℝ × ℝ}

theorem Jet.Range.residual_box (h : j.Range) (hu : |q.1| ≤ r) (hv : |q.2| ≤ r)
    (hr : 0 < r) (small : r ≤ 1/10000) :
    |resE (j.P q.2) (j.A q.1 q.2) (j.B q.1 q.2)| ≤ 10^6*r^2 ∧
    |resF (j.P q.2) (j.B q.1 q.2) (j.C q.1 q.2)| ≤ 10^6*r^2 := by
  have unit {x : ℝ} (e : |x| ≤ r) : |x/r| ≤ 1 := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr (by simpa using e)
  simpa only [mul_div_cancel₀ _ hr.ne'] using
    h.residuals (unit hu) (unit hv) ((abs_of_pos hr).trans_le small)

theorem Potential.corrected_cost {s : ℝ} (P : Potential s)
    (h : j.Range) (small : r ≤ 1/10000) (hr : 0 < r)
    (hu : |q.1| ≤ r) (hv : |q.2| ≤ r) (hp : 1/20 ≤ j.P q.2)
    (hh : ‖iteratedFDeriv ℝ 2 P.H q‖ ≤ 1/4) :
    let a := P.correction.a j q
    let b := P.correction.b j q
    let c := P.correction.d j q
    (metric (j.P q.2) a b c).norm2 ≤
      10^9*(10^6*r^2 + 26*‖iteratedFDeriv ℝ 2 P.H q‖)^2 := by
  obtain ⟨pos,lo,ha,hb,_⟩ := h.mixed_box (hu.trans small) (hv.trans small)
  obtain ⟨he,hf⟩ := h.residual_box hu hv hr small
  obtain ⟨da,db,dc⟩ := P.hessian q
  have up : |j.P q.2| ≤ 1 := (abs_of_pos pos).trans_le (sub_le_self _ (sq_nonneg _))
  obtain ⟨a,b⟩ := residual_perturb up ha hb he hf da db dc hh
  refine strain_coarse hp ?_ ?_ a b ?_
  · unfold Correction.a
    linarith only [lo,(abs_le.mp (da.trans hh)).1]
  · exact (abs_add_le _ _).trans ((add_le_add hb (db.trans hh)).trans (by norm_num))
  · linarith only [pow_le_pow_left₀ hr.le small 2,hh]

end Thomson.Competitor.Cylinder
