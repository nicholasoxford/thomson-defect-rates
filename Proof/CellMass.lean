module

public import CellMassMap
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Gaussian mass in triangular coordinates

The triangular coordinate change is triangular with diagonal product
one. After completing the square, translating the first coordinate
independently on each horizontal line removes the mixed term. The
Gaussian integral in each direction then gives exactly the factor
required by the determinant-one hypothesis.
-/
noncomputable section
namespace Thomson.Competitor.Planar
open Real MeasureTheory

private theorem shifted_line (a s : ℝ) :
    (∫ x : ℝ, exp (-a * (x+s)^2)) = √(π/a) := by
  rw [integral_add_right_eq_self (fun x : ℝ => exp (-a*x^2)) s, integral_gaussian]

private theorem sheared_gaussian {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ → ℝ} (hu : Continuous u) (v : ℝ) :
    (∫ z : Vec, exp (-a * (z.1 + u z.2)^2) * exp (-b * (z.2+v)^2)) =
      √(π/a) * √(π/b) := by
  let f := fun z : Vec => exp (-a * (z.1 + u z.2)^2) * exp (-b * (z.2+v)^2)
  have c : Continuous f := by unfold f; fun_prop
  have nn (z : Vec) : 0 ≤ f z := by unfold f; positivity
  have row (y : ℝ) : (∫ x : ℝ, f (x,y)) = √(π/a) * exp (-b * (y+v)^2) := by
    simp only [f,integral_mul_const,shifted_line]
  have i : Integrable f ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' c.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with y
      exact ((integrable_exp_neg_mul_sq ha).comp_add_right (u y)).mul_const (exp (-b * (y+v)^2))
    · simp only [Real.norm_eq_abs, abs_of_nonneg (nn _), row]
      exact ((integrable_exp_neg_mul_sq hb).comp_add_right v).const_mul _
  change (∫ z, f z) = _
  rw [Measure.volume_eq_prod, integral_prod_symm f i]
  simp only [row, integral_const_mul, shifted_line]

private theorem complete_square {g : Strain} (h : 0 < 1+g.a) (hd : g.det = 1)
    (x y : ℝ) :
    quad g (x,y) = (1+g.a) * (x + g.b/(1+g.a)*y)^2 + y^2/(1+g.a) := by
  simp only [quad]
  field_simp
  unfold Strain.det at hd
  linarith only [congrArg (fun r : ℝ => r*y^2) hd]

private theorem triangular_prod :
    √(2/√3) * (√(2/√3)*√3/2) = (1:ℝ) := by
  rw [← mul_div_assoc, ← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  field_simp

theorem gauss_lattice_mass {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    {t : ℝ} (ht : 0 < t) (p : Vec) :
    (∫ u : Vec, gauss g t (latticeMap u - p)) = 1/t := by
  have h : 0 < 1+g.a := by
    have hp := quad_pos hg (show ((1,0) : Vec) ≠ 0 by simp)
    simpa [quad] using hp
  let s : ℝ := √(2/√3)
  let k : ℝ := s*√3/2
  have hs : 0 < s := by unfold s; positivity
  have hk : 0 < k := by unfold k; positivity
  have sk : s*k = 1 := triangular_prod
  let a := π*t*(1+g.a)*s^2
  let b := π*t*k^2/(1+g.a)
  let w := fun y : ℝ => y/2 + (g.b/(1+g.a)*(k*y - p.2) - p.1)/s
  let v := -p.2/k
  have cw : Continuous w := by unfold w; fun_prop
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ab : a*b = (π*t)^2 := by
    calc
      _ = (π*t)^2 * (s*k)^2 := by unfold a b; field_simp
      _ = _ := by rw [sk,one_pow,mul_one]
  have eq (z : Vec) : gauss g t (latticeMap z - p) =
      exp (-a * (z.1 + w z.2)^2) * exp (-b * (z.2+v)^2) := by
    have m : latticeMap z - p = (s*(z.1+z.2/2)-p.1,k*z.2-p.2) := by
      apply Prod.ext
      · rfl
      · simp only [latticeMap, Prod.snd_sub, k, s]
        ring
    have x : s*(z.1+z.2/2)-p.1 + g.b/(1+g.a)*(k*z.2-p.2) = s*(z.1 + w z.2) := by
      unfold w
      rw [mul_add s z.1, mul_add s z.1, mul_add s (z.2/2), mul_div_cancel₀ _ hs.ne']
      ring
    have y : k*z.2-p.2 = k*(z.2 + v) := by
      rw [mul_add, show k*v = -p.2 by unfold v; field_simp]
      ring
    rw [gauss, m, complete_square h hd, x, y, ← exp_add]
    congr 1
    unfold a b
    ring
  simp_rw [eq]
  rw [sheared_gaussian ha hb cw v, ← Real.sqrt_mul (by positivity),
    div_mul_div_comm, ab, ← sq, ← div_pow, Real.sqrt_sq (by positivity)]
  field_simp

theorem gauss_lattice_integrable {g : Strain} (hg : g.norm2 ≤ 1/16) (hd : g.det = 1)
    {t : ℝ} (ht : 0 < t) (p : Vec) :
    Integrable (fun u : Vec => gauss g t (latticeMap u - p)) := by
  by_contra bad
  exact (one_div_pos.mpr ht).ne' ((gauss_lattice_mass hg hd ht p).symm.trans (integral_undef bad))

end Thomson.Competitor.Planar
