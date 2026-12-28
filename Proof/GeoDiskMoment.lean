module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted disk moments and kernel polarization

The measure μ may already contain the radial factor w. In the intended
application X is the source coordinate, Y is the centered development,
V is DY applied to JX, D is det DY, and δ bounds both the signed area
loss and the squared-length excess. The weighted Stokes identity and the
one-sided segment estimate remain inputs. No disk smoothness, triangulation,
or change of variables is asserted here.
-/

noncomputable section
namespace Thomson.DyadicGeo.DiskMoment
open MeasureTheory

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) := u.1 * v.1 + u.2 * v.2

def sq (u : Plane) := u.1 ^ 2 + u.2 ^ 2

def det (u v : Plane) := u.1 * v.2 - u.2 * v.1

theorem det_bound (u v : Plane) : 2 * det u v ≤ sq u + sq v := by
  unfold det sq
  linarith only [sq_nonneg (u.1 - v.2), sq_nonneg (u.2 + v.1)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X Y V : α → Plane} {f g D δ : α → ℝ} {R : ℝ}

/-- Integrals of the two coordinates against an arbitrary signed test. -/
def moment (μ : Measure α) (f : α → ℝ) (Y : α → Plane) : Plane :=
  (∫ p, f p * (Y p).1 ∂μ, ∫ p, f p * (Y p).2 ∂μ)

def pair (Y : α → Plane) (z : α × α) := sq (Y z.1 - Y z.2)

structure Moments (μ : Measure α) (f : α → ℝ) (Y : α → Plane) : Prop where
  mass : Integrable f μ
  x : Integrable (fun p => f p * (Y p).1) μ
  y : Integrable (fun p => f p * (Y p).2) μ
  second : Integrable (fun p => f p * sq (Y p)) μ

variable [IsFiniteMeasure μ]

/-- The full product integral, allowing signed kernels and nonzero mass. -/
theorem polarization (hf : Moments μ f Y) (hg : Moments μ g Y) :
    Integrable (fun z : α × α => f z.1 * g z.2 * pair Y z) (μ.prod μ) ∧
    (∫ z : α × α, f z.1 * g z.2 * pair Y z ∂μ.prod μ) =
      (∫ p, f p * sq (Y p) ∂μ) * (∫ p, g p ∂μ) +
      (∫ p, f p ∂μ) * (∫ p, g p * sq (Y p) ∂μ) -
      2 * dot (moment μ f Y) (moment μ g Y) := by
  have expand (z : α × α) :
      f z.1 * g z.2 * pair Y z =
        (f z.1 * sq (Y z.1)) * g z.2 + f z.1 * (g z.2 * sq (Y z.2)) -
        2 * ((f z.1 * (Y z.1).1) * (g z.2 * (Y z.2).1) +
        (f z.1 * (Y z.1).2) * (g z.2 * (Y z.2).2)) := by
    simp only [pair, sq, Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [expand]
  have h₁ := hf.second.mul_prod hg.mass
  have h₂ := hf.mass.mul_prod hg.second
  have h₃ := hf.x.mul_prod hg.x
  have h₄ := hf.y.mul_prod hg.y
  refine ⟨(h₁.add h₂).sub ((h₃.add h₄).const_mul 2), ?_⟩
  refine (integral_sub (h₁.add h₂) ((h₃.add h₄).const_mul 2)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂, integral_const_mul, integral_add h₃ h₄]
  rw [integral_prod_mul (fun p => f p * sq (Y p)) g,
    integral_prod_mul f (fun p => g p * sq (Y p)),
    integral_prod_mul (fun p => f p * (Y p).1) (fun p => g p * (Y p).1),
    integral_prod_mul (fun p => f p * (Y p).2) (fun p => g p * (Y p).2)]
  rfl

theorem polarization_zero (hf : Moments μ f Y) (hg : Moments μ g Y)
    (h₁ : (∫ p, f p ∂μ) = 0) (h₂ : (∫ p, g p ∂μ) = 0) :
    (∫ z : α × α, f z.1 * g z.2 * pair Y z ∂μ.prod μ) =
      -(2 * dot (moment μ f Y) (moment μ g Y)) := by
  rw [(polarization hf hg).2, h₁, h₂, mul_zero, zero_mul, add_zero, zero_sub]

theorem centered (h : Moments μ (fun _ => 1) Y)
    (hc : moment μ (fun _ => 1) Y = 0) :
    Integrable (pair Y) (μ.prod μ) ∧
    (∫ z, pair Y z ∂μ.prod μ) = 2 * μ.real Set.univ * ∫ p, sq (Y p) ∂μ := by
  obtain ⟨hi, eq⟩ := polarization h h
  rw [hc] at eq
  simp only [one_mul, integral_const, smul_eq_mul, mul_one, dot, Prod.fst_zero,
    Prod.snd_zero, add_zero, mul_zero, sub_zero] at eq hi
  exact ⟨hi, eq.trans (by ring)⟩

/-- The disk factor is twice the ratio W/w. The two Stokes equalities
are for the development and the identity map respectively. -/
structure WeightedArea (μ : Measure α) (R : ℝ) (X Y V : α → Plane) (D δ : α → ℝ) : Prop where
  inside : ∀ᵐ p ∂μ, sq (X p) ≤ R ^ 2
  area : ∀ᵐ p ∂μ, 1 - δ p ≤ D p
  speed : ∀ᵐ p ∂μ, sq (V p) ≤ (1 + δ p) * sq (X p)
  error_int : Integrable δ μ
  det_int : Integrable (fun p => det (Y p) (V p)) μ
  area_int : Integrable (fun p => (R ^ 2 - sq (X p)) * D p) μ
  stokes : (∫ p, (R ^ 2 - sq (X p)) * D p ∂μ) = 2 * ∫ p, det (Y p) (V p) ∂μ
  base : (∫ p, R ^ 2 - sq (X p) ∂μ) = 2 * ∫ p, sq (X p) ∂μ

theorem moment_lower (h : WeightedArea μ R X Y V D δ)
    (ix : Integrable (fun p => sq (X p)) μ) (iy : Integrable (fun p => sq (Y p)) μ) :
    (∫ p, sq (X p) ∂μ) ≤ (∫ p, sq (Y p) ∂μ) + R ^ 2 * ∫ p, δ p ∂μ := by
  have ir := (integrable_const (μ := μ) (R ^ 2)).sub ix
  have est := integral_mono_ae ((h.det_int.const_mul 2).add ir)
    (((iy.add ix).add h.area_int).add (h.error_int.const_mul (R ^ 2))) (by
      filter_upwards [h.inside,h.area,h.speed] with p hp hd hv
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith only [det_bound (Y p) (V p), hv,
        mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hp)])
  rw [integral_add' (h.det_int.const_mul 2) ir,
    integral_add' ((iy.add ix).add h.area_int) (h.error_int.const_mul (R ^ 2)),
    integral_add' (iy.add ix) h.area_int, integral_add' iy ix] at est
  simp only [Pi.sub_apply, integral_const_mul, h.stokes, h.base] at est
  linarith only [est]

/-- The integral form of the signed pair estimate for centered coordinates.
Only the lower bound from weighted area is used here. -/
theorem pair_lower (h : WeightedArea μ R X Y V D δ)
    (hx : Moments μ (fun _ => 1) X) (hy : Moments μ (fun _ => 1) Y)
    (cx : moment μ (fun _ => 1) X = 0) (cy : moment μ (fun _ => 1) Y = 0) :
    -(2 * μ.real Set.univ * (R ^ 2 * ∫ p, δ p ∂μ)) ≤
      ∫ z, pair Y z - pair X z ∂μ.prod μ := by
  obtain ⟨ix, ex⟩ := centered hx cx
  obtain ⟨iy, ey⟩ := centered hy cy
  rw [integral_sub iy ix, ex, ey]
  have low := moment_lower h (by simpa only [one_mul] using hx.second)
    (by simpa only [one_mul] using hy.second)
  have hp : 0 ≤ 2 * μ.real Set.univ := mul_nonneg zero_le_two measureReal_nonneg
  linarith only [mul_le_mul_of_nonneg_left low hp]

/-- A bound on expansion and the lower moment estimate together bound
absolute distortion. A separate measure may be used for the expansion cost. -/
theorem pair_absolute (h : WeightedArea μ R X Y V D δ)
    (hx : Moments μ (fun _ => 1) X) (hy : Moments μ (fun _ => 1) Y)
    (cx : moment μ (fun _ => 1) X = 0) (cy : moment μ (fun _ => 1) Y = 0)
    {E : ℝ} (segment : (∫ z, max (pair Y z - pair X z) 0 ∂μ.prod μ) ≤ E) :
    (∫ z, |pair Y z - pair X z| ∂μ.prod μ) ≤
      2 * E + 2 * μ.real Set.univ * (R ^ 2 * ∫ p, δ p ∂μ) := by
  have low := pair_lower h hx hy cx cy
  have hi : Integrable (fun z => pair Y z - pair X z) (μ.prod μ) :=
    (centered hy cy).1.sub (centered hx cx).1
  have eq (a : ℝ) : |a| = 2 * max a 0 - a := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, max_eq_left ha]
      ring
    · rw [abs_of_nonpos ha, max_eq_right ha, mul_zero, zero_sub]
  simp only [eq]
  rw [integral_sub (hi.pos_part.const_mul 2) hi, integral_const_mul]
  linarith only [low, segment]

/-- Zero-mass derivative kernels only see pairwise distortion. A support
restriction may be encoded by setting the kernels to zero off the inner disk. -/
theorem kernel_transfer (hxf : Moments μ f X) (hxg : Moments μ g X)
    (hyf : Moments μ f Y) (hyg : Moments μ g Y)
    (hf : (∫ p, f p ∂μ) = 0) (hg : (∫ p, g p ∂μ) = 0)
    (hi : Integrable (fun z => pair Y z - pair X z) (μ.prod μ))
    {C : ℝ} (hbound : ∀ᵐ z : α × α ∂μ.prod μ, |f z.1 * g z.2| ≤ C) :
    2 * |dot (moment μ f Y) (moment μ g Y) - dot (moment μ f X) (moment μ g X)| ≤
      C * ∫ z, |pair Y z - pair X z| ∂μ.prod μ := by
  have comp : |∫ z : α × α, f z.1 * g z.2 * pair Y z -
      f z.1 * g z.2 * pair X z ∂μ.prod μ| ≤
      ∫ z, C * |pair Y z - pair X z| ∂μ.prod μ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (((polarization hyf hyg).1.sub (polarization hxf hxg).1).abs) (hi.abs.const_mul C) ?_)
    filter_upwards [hbound] with z hz
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have e (a b : ℝ) : -(2*a) - -(2*b) = -(2*(a-b)) := by ring
  rw [integral_sub (polarization hyf hyg).1 (polarization hxf hxg).1,
    polarization_zero hyf hyg hf hg, polarization_zero hxf hxg hf hg,
    e, abs_neg, abs_mul, abs_of_pos zero_lt_two,
    integral_const_mul] at comp
  exact comp

/-- For a radial weight of mass m the segment estimate is 16 m R² I,
with I the unweighted strain integral. This gives 34 m R² I. When
m = π R² / 2 this equals 17 π R⁴ I. -/
theorem pair_scaled (h : WeightedArea μ R X Y V D δ)
    (hx : Moments μ (fun _ => 1) X) (hy : Moments μ (fun _ => 1) Y)
    (cx : moment μ (fun _ => 1) X = 0) (cy : moment μ (fun _ => 1) Y = 0)
    {I : ℝ} (cost : (∫ p, δ p ∂μ) ≤ I)
    (segment : (∫ z, max (pair Y z - pair X z) 0 ∂μ.prod μ) ≤
      16 * μ.real Set.univ * R ^ 2 * I) :
    (∫ z, |pair Y z - pair X z| ∂μ.prod μ) ≤ 34 * μ.real Set.univ * R ^ 2 * I := by
  refine (pair_absolute h hx hy cx cy segment).trans ?_
  have hp : 0 ≤ 2 * μ.real Set.univ * R ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two measureReal_nonneg) (sq_nonneg R)
  linarith only [mul_le_mul_of_nonneg_left cost hp]

end Thomson.DyadicGeo.DiskMoment
