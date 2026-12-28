module

public import AtlasMixedBox
public import AtlasRootDeriv

@[expose] public section

/-!
# Stable images under a perturbation of the cubic potential

Only the two first derivatives of the perturbation and the three entries
of its Hessian are used. Boundary data are required only on the two sides
relevant to each partial, not on any interior annulus.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Set

structure Correction (r : ℝ) where
  X : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  A : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  C : ℝ → ℝ → ℝ
  derivs : ∀ u Y, |u| ≤ r → |Y| ≤ r →
    HasDerivAt (fun t => X t Y) (A u Y) u ∧ HasDerivAt (X u) (C u Y) Y ∧
    HasDerivAt (fun t => V t Y) (B u Y) u ∧ HasDerivAt (V u) (A u Y) Y
  small : ∀ u Y, |u| ≤ r → |Y| ≤ r →
    |A u Y| ≤ 1/4 ∧ |B u Y| ≤ 1/4 ∧ |C u Y| ≤ 1/4
  endsX : ∀ u Y, |u| = r → |Y| ≤ r → X u Y = 0
  endsV : ∀ u Y, |u| ≤ r → |Y| = r → V u Y = 0

namespace Correction

variable {r : ℝ} {j : Jet}

def zero (r : ℝ) : Correction r where
  X _ _ := 0
  V _ _ := 0
  A _ _ := 0
  B _ _ := 0
  C _ _ := 0
  derivs u Y _ _ := ⟨hasDerivAt_const u 0,hasDerivAt_const Y 0,
    hasDerivAt_const u 0,hasDerivAt_const Y 0⟩
  small _ _ _ _ := by norm_num
  endsX _ _ _ _ := rfl
  endsV _ _ _ _ := rfl

private theorem limit {a d : ℝ} (ha : |a| ≤ 6) (hd : |d| ≤ 1/4) : |a+d| ≤ 7 :=
  (abs_add_le a d).trans (by linarith only [ha,hd])

variable (c : Correction r)

theorem first (x₀ : ℝ) (h : j.Range) (hr : 0 < r) (hs : r ≤ 1/10000) :
    BoxFiber r r (fun u Y => j.longitude x₀ u Y + c.X u Y) := by
  refine ⟨hr,?_,?_⟩
  · intro u Y hu hy
    obtain ⟨_,a,b,_,_⟩ := h.mixed_box (hu.trans hs) (hy.trans hs)
    have d := j.longitude_deriv x₀ (hasDerivAt_id' u) (hasDerivAt_const u Y)
    simp only [mul_one,mul_zero,add_zero] at d
    exact ⟨_,d.add (c.derivs u Y hu hy).1,
      by linarith only [a,(abs_le.mp (c.small u Y hu hy).1).1],limit b (c.small u Y hu hy).1⟩
  · intro u Y hu hy
    have d := j.longitude_deriv x₀ (hasDerivAt_const Y u) (hasDerivAt_id' Y)
    simp only [mul_one,mul_zero,zero_add] at d
    exact ⟨_,d.add (c.derivs u Y hu hy).2.1,
      limit (h.mixed_box (hu.trans hs) (hy.trans hs)).2.2.2.2 (c.small u Y hu hy).2.2⟩

theorem second (h : j.Range) (hr : 0 < r) (hs : r ≤ 1/10000) :
    BoxFiber r r (fun Y u => j.ordinate u Y + c.V u Y) := by
  refine ⟨hr,?_,?_⟩
  · intro Y u hy hu
    obtain ⟨_,a,b,_,_⟩ := h.mixed_box (hu.trans hs) (hy.trans hs)
    have d := j.ordinate_deriv (hasDerivAt_const Y u) (hasDerivAt_id' Y)
    simp only [mul_one,mul_zero,zero_add] at d
    exact ⟨_,d.add (c.derivs u Y hu hy).2.2.2,
      by linarith only [a,(abs_le.mp (c.small u Y hu hy).1).1],limit b (c.small u Y hu hy).1⟩
  · intro Y u hy hu
    have d := j.ordinate_deriv (hasDerivAt_id' u) (hasDerivAt_const u Y)
    simp only [mul_one,mul_zero,add_zero] at d
    exact ⟨_,d.add (c.derivs u Y hu hy).2.2.1,
      limit ((h.mixed_box (hu.trans hs) (hy.trans hs)).2.2.2.1.trans (by norm_num))
        (c.small u Y hu hy).2.1⟩

def patch (x₀ : ℝ) (h : j.Range) (hr : 0 < r) (hs : r ≤ 1/10000) : MixedBox where
  r := r
  s := r
  z := j.z
  X u Y := j.longitude x₀ u Y + c.X u Y
  V u Y := j.ordinate u Y + c.V u Y
  first := c.first x₀ h hr hs
  second := c.second h hr hs

variable (x₀ : ℝ) (h : j.Range) (hr : 0 < r) (hs : r ≤ 1/10000)

theorem source_eq : (c.patch x₀ h hr hs).source = ((zero r).patch x₀ h hr hs).source := by
  ext p
  rw [MixedBox.mem_source,MixedBox.mem_source]
  change (|p.2-j.z| < r ∧ _) ↔ (|p.2-j.z| < r ∧ _)
  refine and_congr_right fun hy => ?_
  have lo := c.endsX (-r) _ (by rw [abs_neg,abs_of_pos hr]) hy.le
  have hi := c.endsX r _ (abs_of_pos hr) hy.le
  simp only [patch,zero,lo,hi]

theorem target_eq : (c.patch x₀ h hr hs).target = ((zero r).patch x₀ h hr hs).target := by
  ext p
  rw [MixedBox.mem_target,MixedBox.mem_target]
  change (|p.1| < r ∧ _) ↔ (|p.1| < r ∧ _)
  refine and_congr_right fun hu => ?_
  have lo := c.endsV _ (-r) hu.le (by rw [abs_neg,abs_of_pos hr])
  have hi := c.endsV _ r hu.le (abs_of_pos hr)
  simp only [patch,zero,lo,hi]

theorem source_inner {p : ℝ × ℝ} (hx : |p.1-x₀| ≤ r/64) (hy : |p.2-j.z| ≤ r/64) :
    p ∈ (c.patch x₀ h hr hs).source := by
  rw [c.source_eq,MixedBox.mem_source]
  have y : |p.2-j.z| < r := by linarith only [hy,hr]
  refine ⟨y,((zero r).first x₀ h hr hs).inner y.le ?_⟩
  simp [zero,Jet.longitude,patch]
  linarith only [hx,hy,hr]

theorem target_inner {p : ℝ × ℝ} (hu : |p.1| ≤ r/64) (hv : |p.2| ≤ r/64) :
    p ∈ (c.patch x₀ h hr hs).target := by
  rw [c.target_eq,MixedBox.mem_target]
  have u : |p.1| < r := by linarith only [hu,hr]
  refine ⟨u,((zero r).second h hr hs).inner u.le ?_⟩
  simp [zero,Jet.ordinate]
  linarith only [hu,hv,hr]

end Correction
end Thomson.Competitor.Cylinder

/-!
# Support and inverse stability on the original physical grid

The perturbed equations at a mixed point give an exact residual for the
unperturbed equation. The positive original slope converts that residual
to an error in the selected root.
-/
namespace Thomson.Competitor.Cylinder

namespace Jet.Range

variable {j : Jet} {u v y z r x₀ : ℝ}

private theorem mean_bound (hu : |u| ≤ 1/10000) (hv : |v| ≤ 1/10000) :
    |(u+v)/2| ≤ 1/10000 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp hv]

private theorem slope {a x w : ℝ} (lo : 1/2 ≤ a) (eq : a*x = w) : |x| ≤ 2*|w| := by
  rw [← eq,abs_mul,abs_of_pos (show 0 < a by linarith only [lo])]
  linarith only [mul_le_mul_of_nonneg_right lo (abs_nonneg x)]

theorem longitude_lower (h : j.Range)
    (hu : |u| ≤ 1/10000) (hv : |v| ≤ 1/10000) (hy : |y| ≤ 1/10000)
    (x₀ : ℝ) : |u-v| ≤ 2*|j.longitude x₀ u y - j.longitude x₀ v y| := by
  apply slope (h.mixed_box (mean_bound hu hv) hy).2.1
  unfold A da longitude
  ring

theorem ordinate_lower (h : j.Range)
    (hu : |u| ≤ 1/10000) (hy : |y| ≤ 1/10000) (hz : |z| ≤ 1/10000) :
    |y-z| ≤ 2*|j.ordinate u y - j.ordinate u z| := by
  apply slope (h.mixed_box hu (mean_bound hy hz)).2.1
  unfold A da ordinate
  ring

theorem centered_longitude (h : j.Range)
    (hu : |u| ≤ 1/10000) (hy : |y| ≤ 1/10000)
    (hx : |j.longitude x₀ u y - x₀| ≤ r) (sy : |y| ≤ r) : |u| ≤ 14*r := by
  have hm : |y/2| ≤ 1/10000 := by simpa using mean_bound hy (by norm_num : |(0:ℝ)| ≤ 1/10000)
  have zero : |(0:ℝ)| ≤ 1/10000 := by norm_num
  have bound := mul_le_mul (h.mixed_box zero hm).2.2.2.2 sy (abs_nonneg _) (by norm_num)
  rw [← abs_mul,show j.C 0 (y/2)*y = j.longitude x₀ 0 y-x₀ by unfold C dc longitude; ring] at bound
  have low := h.longitude_lower hu zero hy x₀
  rw [sub_zero] at low
  rw [abs_sub_comm] at bound
  linarith only [low,hx,bound,abs_sub_le (j.longitude x₀ u y) x₀ (j.longitude x₀ 0 y)]

/-- It suffices to verify support on the unchanged physical grid.
The output supplies exactly the two boundary conditions for Correction. -/
theorem endpoints {X V : ℝ → ℝ → ℝ} {s : ℝ} (h : j.Range)
    (small : r ≤ 1/10000) (narrow : 14*s < r)
    (supp : ∀ u y, |u| ≤ r → |y| ≤ r → X u y ≠ 0 ∨ V u y ≠ 0 →
      |j.longitude x₀ u y - x₀| ≤ s ∧ |y| ≤ s) :
    (∀ u y, |u| = r → |y| ≤ r → X u y = 0) ∧
    (∀ u y, |u| ≤ r → |y| = r → V u y = 0) := by
  constructor
  · intro u y hu hy
    by_contra neg
    obtain ⟨hx,sy⟩ := supp u y hu.le hy (Or.inl neg)
    linarith only [h.centered_longitude (hu.le.trans small) (hy.trans small) hx sy,hu,narrow]
  · intro u y hu hy
    by_contra neg
    obtain ⟨_,sy⟩ := supp u y hu hy.le (Or.inr neg)
    linarith only [sy,abs_nonneg y,hy,narrow]

end Jet.Range

namespace Correction

variable {r : ℝ} {j : Jet} (c : Correction r) (x₀ : ℝ) (h : j.Range)
    (hr : 0 < r) (hs : r ≤ 1/10000) {p : ℝ × ℝ}

theorem grid_error (hp : p ∈ (c.patch x₀ h hr hs).source) :
    let q := (c.patch x₀ h hr hs).fromGrid p
    q.2 = p.2-j.z ∧ |q.1-j.solveU x₀ p.1 (p.2-j.z)| ≤ 2*|c.X q.1 q.2| := by
  let b := c.patch x₀ h hr hs
  let q := b.fromGrid p
  let a := (zero r).patch x₀ h hr hs
  let w := a.fromGrid p
  obtain ⟨mq,eq⟩ := b.fromGrid_spec hp
  obtain ⟨mw,ew⟩ := a.fromGrid_spec (by rw [c.source_eq x₀ h hr hs] at hp; exact hp : p ∈ a.source)
  have e : j.longitude x₀ q.1 q.2 + c.X q.1 q.2 = p.1 := congrArg Prod.fst eq
  have z : q.2 = p.2-j.z := eq_sub_of_add_eq (show q.2+j.z = p.2 from congrArg Prod.snd eq)
  have e' : j.longitude x₀ w.1 w.2 + 0 = p.1 := congrArg Prod.fst ew
  have z' : w.2 = p.2-j.z := eq_sub_of_add_eq (show w.2+j.z = p.2 from congrArg Prod.snd ew)
  rw [add_zero, z', ← z] at e'
  have u : |q.1| ≤ 1/10000 := mq.1.le.trans hs
  have v : |w.1| ≤ 1/10000 := mw.1.le.trans hs
  have y : |q.2| ≤ 1/10000 := mq.2.le.trans hs
  change q.2 = _ ∧ |q.1 - _| ≤ 2*|c.X q.1 q.2|
  refine ⟨z,?_⟩
  rw [← z,h.uniqueU v y e']
  have drop := h.longitude_lower u v y x₀
  rw [e',← e,sub_add_cancel_left,abs_neg] at drop
  exact drop

theorem label_error (hp : p ∈ (c.patch x₀ h hr hs).target) :
    let q := (c.patch x₀ h hr hs).fromLabel p
    q.1 = p.1 ∧ |q.2-j.solveY p.1 p.2| ≤ 2*|c.V q.1 q.2| := by
  let b := c.patch x₀ h hr hs
  let q := b.fromLabel p
  let a := (zero r).patch x₀ h hr hs
  let w := a.fromLabel p
  obtain ⟨mq,eq⟩ := b.fromLabel_spec hp
  obtain ⟨mw,ew⟩ := a.fromLabel_spec (by rw [c.target_eq x₀ h hr hs] at hp; exact hp : p ∈ a.target)
  have e : j.ordinate q.1 q.2 + c.V q.1 q.2 = p.2 := congrArg Prod.snd eq
  have z : q.1 = p.1 := by have hz := congrArg Prod.fst eq; exact hz
  have e' : j.ordinate w.1 w.2 + 0 = p.2 := congrArg Prod.snd ew
  have z' : w.1 = p.1 := by have hz := congrArg Prod.fst ew; exact hz
  rw [add_zero, z', ← z] at e'
  have u : |q.1| ≤ 1/10000 := mq.1.le.trans hs
  have y : |q.2| ≤ 1/10000 := mq.2.le.trans hs
  have v : |w.2| ≤ 1/10000 := mw.2.le.trans hs
  change q.1 = _ ∧ |q.2 - _| ≤ 2*|c.V q.1 q.2|
  refine ⟨z,?_⟩
  rw [← z,h.uniqueY u v e']
  have drop := h.ordinate_lower u y v
  rw [e',← e,sub_add_cancel_left,abs_neg] at drop
  exact drop

end Correction
end Thomson.Competitor.Cylinder

