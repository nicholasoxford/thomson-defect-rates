module

public import AtlasRoot

@[expose] public section

/-! # Differentiating the two scalar inverses on the uniform boxes -/
noncomputable section
namespace Thomson.Competitor.Cylinder.Jet

variable {j : Jet} {r t x₀ : ℝ} {x Y u v : ℝ → ℝ} {x' Y' u' v' : ℝ}

theorem longitude_deriv (j : Jet) (x₀ : ℝ) (du : HasDerivAt u u' t)
    (dY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => j.longitude x₀ (u s) (Y s))
      (j.A (u t) (Y t)*u' + j.C (u t) (Y t)*Y') t := by
  have d1 := ((du.const_mul j.a).const_add x₀).add (dY.const_mul j.c)
  have d2 := ((((du.fun_pow 2).const_mul j.m).add
    ((du.const_mul (2*j.n)).mul dY)).add ((dY.fun_pow 2).const_mul j.o)).div_const 2
  refine (d1.add d2).congr_deriv ?_
  unfold A C da dc
  norm_num
  ring

theorem ordinate_deriv (j : Jet) (du : HasDerivAt u u' t) (dY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => j.ordinate (u s) (Y s))
      (j.B (u t) (Y t)*u' + j.A (u t) (Y t)*Y') t := by
  have d1 := (du.const_mul j.b).add (dY.const_mul j.a)
  have d2 := ((((du.fun_pow 2).const_mul j.l).add
    ((du.const_mul (2*j.m)).mul dY)).add ((dY.fun_pow 2).const_mul j.n)).div_const 2
  refine (d1.add d2).congr_deriv ?_
  unfold A B da db
  norm_num
  ring

namespace Range

theorem solveU_deriv (h : j.Range) (hx : |x t-x₀| ≤ r) (hy : |Y t| ≤ r)
    (hr : r ≤ 1/1000000) (dX : HasDerivAt x x' t) (dY : HasDerivAt Y Y' t) :
    let w := j.solveU x₀ (x t) (Y t)
    HasDerivAt (fun s => j.solveU x₀ (x s) (Y s))
      ((x'-j.C w (Y t)*Y') / j.A w (Y t)) t := by
  have dom := (h.dataU hx hy hr).1
  have dG := (dY.const_mul j.n).const_add j.a
  have dF := ((dX.sub_const x₀).sub (dY.const_mul j.c)).sub
    (((dY.fun_pow 2).const_mul j.o).div_const 2)
  refine (nearRoot_deriv dG dF dom.pos dom.disc).congr_deriv ?_
  unfold C A dc da Jet.solveU
  norm_num
  congr 1 <;> ring

theorem solveY_deriv (h : j.Range) (hu : |u t| ≤ r) (hv : |v t| ≤ r)
    (hr : r ≤ 1/1000000) (du : HasDerivAt u u' t) (dv : HasDerivAt v v' t) :
    let w := j.solveY (u t) (v t)
    HasDerivAt (fun s => j.solveY (u s) (v s))
      ((v'-j.B (u t) w*u') / j.A (u t) w) t := by
  have dom := (h.dataY hu hv hr).1
  have dG := (du.const_mul j.m).const_add j.a
  have dF := (dv.sub (du.const_mul j.b)).sub
    (((du.fun_pow 2).const_mul j.l).div_const 2)
  refine (nearRoot_deriv dG dF dom.pos dom.disc).congr_deriv ?_
  unfold B A db da Jet.solveY
  norm_num
  congr 1 <;> ring

theorem backward_deriv (h : j.Range) (hu : |u t| ≤ r) (hv : |v t| ≤ r)
    (hr : r ≤ 1/1000000) (du : HasDerivAt u u' t) (dv : HasDerivAt v v' t) (x₀ : ℝ) :
    let w := j.solveY (u t) (v t)
    let a := j.A (u t) w
    let b := j.B (u t) w
    let c := j.C (u t) w
    HasDerivAt (fun s => (j.backward x₀ (u s,v s)).1) (dx a b c (u',v')) t ∧
    HasDerivAt (fun s => (j.backward x₀ (u s,v s)).2) (dy a b (u',v')) t := by
  have d := h.solveY_deriv hu hv hr du dv
  have small := (h.solveY hu hv hr).2
  have pos := h.mixed_pos (by linarith only [hu,hr] : |u t| ≤ 1/10000)
    (by linarith only [small,hr] : |j.solveY (u t) (v t)| ≤ 1/10000)
  refine ⟨(j.longitude_deriv x₀ du d).congr_deriv ?_,d⟩
  dsimp only [dx]
  field_simp
  ring

theorem forward_deriv (h : j.Range) (hx : |x t-x₀| ≤ r) (hy : |Y t| ≤ r)
    (hr : r ≤ 1/1000000) (dX : HasDerivAt x x' t) (dY : HasDerivAt Y Y' t) :
    let w := j.solveU x₀ (x t) (Y t)
    let a := j.A w (Y t)
    let b := j.B w (Y t)
    let c := j.C w (Y t)
    HasDerivAt (fun s => (j.forward x₀ (x s,Y s)).1) ((x'-c*Y')/a) t ∧
    HasDerivAt (fun s => (j.forward x₀ (x s,Y s)).2) ((b*x'+(a^2-b*c)*Y')/a) t := by
  have d := h.solveU_deriv hx hy hr dX dY
  have small := (h.solveU hx hy hr).2
  have pos := h.mixed_pos (by linarith only [small,hr] : |j.solveU x₀ (x t) (Y t)| ≤ 1/10000)
    (by linarith only [hy,hr] : |Y t| ≤ 1/10000)
  refine ⟨d,(j.ordinate_deriv d dY).congr_deriv ?_⟩
  field_simp
  ring

private theorem ratio_bound {a b x y M K : ℝ} (ha : 1/2 ≤ a) (hb : |b| ≤ K)
    (hx : |x| ≤ M) (hy : |y| ≤ M) : |(x-b*y)/a| ≤ 2*(1+K)*M := by
  have pos : 0 < a := by linarith only [ha]
  have nn := (abs_nonneg _).trans hx
  have kn := (abs_nonneg _).trans hb
  rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add hx (mul_le_mul hb hy (abs_nonneg _) kn)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (1+K)*M by positivity)]

private theorem combination_bound {a b x y M N K J : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ J)
    (hx : |x| ≤ M) (hy : |y| ≤ N) : |a*x+b*y| ≤ K*M+J*N := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb))

theorem backward_speed (h : j.Range) (hu : |u t| ≤ r) (hv : |v t| ≤ r)
    (hr : r ≤ 1/1000000) (du : HasDerivAt u u' t) (dv : HasDerivAt v v' t)
    {M : ℝ} (su : |u'| ≤ M) (sv : |v'| ≤ M) (x₀ : ℝ) :
    |deriv (fun s => (j.backward x₀ (u s,v s)).1) t| ≤ 30*M ∧
    |deriv (fun s => (j.backward x₀ (u s,v s)).2) t| ≤ 4*M := by
  have d := h.solveY_deriv hu hv hr du dv
  have small := (h.solveY hu hv hr).2
  obtain ⟨_,ha,ba,bb,bc⟩ := h.mixed_box
    (by linarith only [hu,hr] : |u t| ≤ 1/10000)
    (by linarith only [small,hr] : |j.solveY (u t) (v t)| ≤ 1/10000)
  have sy := (ratio_bound ha bb sv su).trans_eq (by ring : 2*(1+(1:ℝ))*M = 4*M)
  change |deriv (fun s => j.longitude x₀ (u s) (j.solveY (u s) (v s))) t| ≤ 30*M ∧
    |deriv (fun s => j.solveY (u s) (v s)) t| ≤ 4*M
  rw [(j.longitude_deriv x₀ du d).deriv,d.deriv]
  exact ⟨(combination_bound ba bc su sy).trans_eq (by ring),sy⟩

theorem forward_speed (h : j.Range) (hx : |x t-x₀| ≤ r) (hy : |Y t| ≤ r)
    (hr : r ≤ 1/1000000) (dX : HasDerivAt x x' t) (dY : HasDerivAt Y Y' t)
    {M : ℝ} (sx : |x'| ≤ M) (sy : |Y'| ≤ M) :
    |deriv (fun s => (j.forward x₀ (x s,Y s)).1) t| ≤ 14*M ∧
    |deriv (fun s => (j.forward x₀ (x s,Y s)).2) t| ≤ 20*M := by
  have d := h.solveU_deriv hx hy hr dX dY
  have small := (h.solveU hx hy hr).2
  obtain ⟨_,ha,ba,bb,bc⟩ := h.mixed_box
    (by linarith only [small,hr] : |j.solveU x₀ (x t) (Y t)| ≤ 1/10000)
    (by linarith only [hy,hr] : |Y t| ≤ 1/10000)
  have su := (ratio_bound ha bc sx sy).trans_eq (by ring : 2*(1+(6:ℝ))*M = 14*M)
  change |deriv (fun s => j.solveU x₀ (x s) (Y s)) t| ≤ 14*M ∧
    |deriv (fun s => j.ordinate (j.solveU x₀ (x s) (Y s)) (Y s)) t| ≤ 20*M
  rw [d.deriv,(j.ordinate_deriv d dY).deriv]
  exact ⟨su,(combination_bound bb ba su sy).trans_eq (by ring)⟩

end Range
end Thomson.Competitor.Cylinder.Jet
