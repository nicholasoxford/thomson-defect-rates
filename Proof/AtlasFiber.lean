module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The monotone scalar equation on a rectangle

The unknown is the first argument. A uniform positive derivative in this
argument and a transverse derivative bound give a quantitative inverse,
without any convexity assumption on the image of the rectangle.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Set

structure BoxFiber (r s : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < r
  main : ∀ u y, |u| ≤ r → |y| ≤ s →
    ∃ a, HasDerivAt (fun t => f t y) a u ∧ 1/4 ≤ a ∧ |a| ≤ 7
  cross : ∀ u y, |u| ≤ r → |y| ≤ s →
    ∃ c, HasDerivAt (f u) c y ∧ |c| ≤ 7

namespace BoxFiber

variable {r s u v y z x : ℝ} {f g : ℝ → ℝ → ℝ}

private theorem secant_pos {F : ℝ → ℝ} {P : ℝ → Prop}
    (d : ∀ t, |t| ≤ r → ∃ a, HasDerivAt F a t ∧ P a)
    (hu : |u| ≤ r) (hv : |v| ≤ r) (lt : u < v) :
    ∃ a, P a ∧ F v - F u = a*(v-u) := by
  have data (t : ℝ) (ht : t ∈ Icc u v) : ∃ a, HasDerivAt F a t ∧ P a :=
    d t (abs_le.mpr ⟨(abs_le.mp hu).1.trans ht.1, ht.2.trans (abs_le.mp hv).2⟩)
  obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope F lt
    (fun t ht => (data t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (data t (Ioo_subset_Icc_self ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨a,da,pa⟩ := data c (Ioo_subset_Icc_self hc)
  rw [da.deriv] at eq
  exact ⟨a,pa,((eq_div_iff (sub_pos.mpr lt).ne').mp eq).symm⟩

private theorem secant {F : ℝ → ℝ} {P : ℝ → Prop}
    (d : ∀ t, |t| ≤ r → ∃ a, HasDerivAt F a t ∧ P a)
    (hu : |u| ≤ r) (hv : |v| ≤ r) :
    ∃ a, P a ∧ F v - F u = a*(v-u) := by
  rcases lt_trichotomy u v with h|rfl|h
  · exact secant_pos d hu hv h
  · obtain ⟨a,_,pa⟩ := d u hu
    exact ⟨a,pa,by simp⟩
  · obtain ⟨a,pa,eq⟩ := secant_pos d hv hu h
    exact ⟨a,pa,by linarith only [eq]⟩

theorem along (b : BoxFiber r s f) (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hy : |y| ≤ s) :
    ∃ a, (1/4 ≤ a ∧ |a| ≤ 7) ∧ f v y - f u y = a*(v-u) :=
  secant (F := fun t => f t y) (fun t ht => b.main t y ht hy) hu hv

theorem across (b : BoxFiber r s f) (hu : |u| ≤ r) (hy : |y| ≤ s) (hz : |z| ≤ s) :
    |f u y - f u z| ≤ 7*|y-z| := by
  obtain ⟨a,pa,eq⟩ := secant (F := f u) (P := fun a => |a| ≤ 7)
    (fun t ht => b.cross u t hu ht) hz hy
  rw [eq,abs_mul]
  exact mul_le_mul_of_nonneg_right pa (abs_nonneg _)

theorem bounds (b : BoxFiber r s f)
    (hu : |u| ≤ r) (hy : |y| ≤ s) (hv : |v| ≤ r) (hz : |z| ≤ s) :
    |f u y - f v z| ≤ 7*(|u-v|+|y-z|) ∧
    |u-v| ≤ 4*(|f u y - f v z|+7*|y-z|) := by
  obtain ⟨a,⟨ha,pa⟩,eq⟩ := b.along hv hu hy
  have e := congrArg abs eq
  rw [abs_mul] at e
  rw [abs_of_pos (show 0 < a by linarith only [ha])] at e pa
  have cross := b.across hv hy hz
  constructor
  · linarith only [abs_sub_le (f u y) (f v y) (f v z),cross,e,
      mul_le_mul_of_nonneg_right pa (abs_nonneg (u-v))]
  · rw [abs_sub_comm (f v y)] at cross
    linarith only [abs_sub_le (f u y) (f v z) (f v y),cross,e,
      mul_le_mul_of_nonneg_right ha (abs_nonneg (u-v))]

theorem mono (b : BoxFiber r s f) (hy : |y| ≤ s) :
    StrictMonoOn (fun t => f t y) (Icc (-r) r) := by
  intro u hu v hv lt
  obtain ⟨a,⟨ha,_⟩,eq⟩ := b.along (abs_le.mpr hu) (abs_le.mpr hv) hy
  exact sub_pos.mp (eq.symm ▸ mul_pos (by linarith only [ha] : 0 < a) (sub_pos.mpr lt))

theorem image (b : BoxFiber r s f) (hy : |y| ≤ s) :
    (fun t => f t y) '' Ioo (-r) r = Ioo (f (-r) y) (f r y) := by
  have cont : ContinuousOn (fun t => f t y) (Icc (-r) r) :=
    fun t ht => (b.main t y (abs_le.mpr ht) hy).choose_spec.1.continuousAt.continuousWithinAt
  exact cont.image_Ioo_of_strictMonoOn (by linarith only [b.pos]) (b.mono hy)

theorem existsUnique (b : BoxFiber r s f) (hy : |y| ≤ s)
    (hx : x ∈ Ioo (f (-r) y) (f r y)) :
    ∃! u, |u| < r ∧ f u y = x := by
  rw [← b.image hy] at hx
  obtain ⟨u,hu,hx⟩ := hx
  exact ⟨u,⟨abs_lt.mpr hu,hx⟩,fun v hv => (b.mono hy).injOn (abs_le.mp hv.1.le)
    (Ioo_subset_Icc_self hu) (hv.2.trans hx.symm)⟩

theorem image_eq (b : BoxFiber r s f) (c : BoxFiber r s g) (hy : |y| ≤ s)
    (lo : f (-r) y = g (-r) y) (hi : f r y = g r y) :
    (fun t => f t y) '' Ioo (-r) r = (fun t => g t y) '' Ioo (-r) r := by
  rw [b.image hy,c.image hy,lo,hi]

/-- A fixed interval in the image near the original center. -/
theorem inner (b : BoxFiber r s f) (hy : |y| ≤ s)
    (small : |x-f 0 0| + 7*|y| < r/4) : x ∈ Ioo (f (-r) y) (f r y) := by
  have zr : |(0:ℝ)| ≤ r := by simpa only [abs_zero] using b.pos.le
  have zs : |(0:ℝ)| ≤ s := (abs_zero.trans_le ((abs_nonneg _).trans hy))
  have high : |r| ≤ r := (abs_of_pos b.pos).le
  obtain ⟨a,⟨ha,_⟩,ea⟩ := b.along (by rw [abs_neg]; exact high : |-r| ≤ r) zr hy
  obtain ⟨c,⟨hc,_⟩,ec⟩ := b.along zr high hy
  have cross := b.across zr hy zs
  rw [sub_zero] at cross
  rw [zero_sub,neg_neg] at ea
  rw [sub_zero] at ec
  constructor
  · linarith only [ea,mul_le_mul_of_nonneg_right ha b.pos.le,cross,small,
      le_abs_self (f 0 y - f 0 0),neg_le_abs (x-f 0 0)]
  · linarith only [ec,mul_le_mul_of_nonneg_right hc b.pos.le,cross,small,
      neg_le_abs (f 0 y - f 0 0),le_abs_self (x-f 0 0)]

end BoxFiber
end Thomson.Competitor.Cylinder

