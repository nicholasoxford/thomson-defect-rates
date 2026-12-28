module

public import AtlasBulk
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The positive-slope branch of the mixed-coordinate equations

The rationalized quadratic formula for A u² + H u = D has no division
by A. The same branch therefore handles a zero quadratic coefficient.
The longitude and ordinate equations of the cylinder jet each have this
form with positive H. The inverse is unique on the whole mixed box.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder
open Real Filter Topology

def nearRoot (A H D : ℝ) := 2*D / (H + √(H^2+4*A*D))

variable {A H D u : ℝ}

theorem nearRoot_eq (hh : 0 < H) (hd : 0 < H^2+4*A*D) :
    A*(nearRoot A H D)^2 + H*nearRoot A H D = D := by
  have pos : 0 < H + √(H^2+4*A*D) := by positivity
  have sq := Real.sq_sqrt hd.le
  unfold nearRoot
  generalize √(H^2+4*A*D) = z at sq pos ⊢
  field_simp
  linear_combination -D * sq

theorem nearRoot_slope (hh : 0 < H) (hd : 0 < H^2+4*A*D) :
    H+2*A*nearRoot A H D = √(H^2+4*A*D) := by
  have pos : 0 < H + √(H^2+4*A*D) := by positivity
  have sq := Real.sq_sqrt hd.le
  unfold nearRoot
  generalize √(H^2+4*A*D) = z at sq pos ⊢
  field_simp
  linear_combination -sq

theorem nearRoot_unique (hh : 0 < H) (hp : 0 < H+2*A*u)
    (eq : A*u^2 + H*u = D) : nearRoot A H D = u := by
  have sq : H^2+4*A*D = (H+2*A*u)^2 := by rw [← eq]; ring
  have pos : 0 < H+(H+2*A*u) := add_pos hh hp
  rw [nearRoot,sq,sqrt_sq hp.le,div_eq_iff pos.ne', ← eq]
  ring

theorem nearRoot_deriv {G F : ℝ → ℝ} {g f t : ℝ}
    (dG : HasDerivAt G g t) (dF : HasDerivAt F f t)
    (hh : 0 < G t) (hd : 0 < (G t)^2+4*A*F t) :
    HasDerivAt (fun s => nearRoot A (G s) (F s))
      ((f - g*nearRoot A (G t) (F t)) / (G t+2*A*nearRoot A (G t) (F t))) t := by
  let r := fun s => nearRoot A (G s) (F s)
  have disc := (dG.fun_pow 2).add (dF.const_mul (4*A))
  have den : 0 < G t + √((G t)^2+4*A*F t) := by positivity
  have differentiates : ∃ v, HasDerivAt r v t :=
    ⟨_,(dF.const_mul 2).fun_div (dG.add (disc.sqrt hd.ne')) den.ne'⟩
  obtain ⟨v,dv⟩ := differentiates
  have eq : (fun s => A*(r s)^2 + G s*r s) =ᶠ[𝓝 t] F := by
    filter_upwards [dG.continuousAt.eventually (Ioi_mem_nhds hh),
      disc.continuousAt.eventually (Ioi_mem_nhds hd)] with s hs hs'
    exact nearRoot_eq hs hs'
  have de := (((dv.fun_pow 2).const_mul A).add (dG.mul dv)).unique
    (dF.congr_of_eventuallyEq eq)
  have nz : 0 < G t + 2*A*r t := by
    unfold r
    rw [nearRoot_slope hh hd]
    exact sqrt_pos.mpr hd
  refine dv.congr_deriv ?_
  change v = (f - g*r t)/(G t + 2*A*r t)
  rw [eq_div_iff nz.ne']
  norm_num at de
  linarith only [de]

structure RootBox (A H D : ℝ) : Prop where
  quad : |A| ≤ 300
  linear : 1/2 ≤ H
  input : |D| ≤ 1/40000

namespace RootBox

theorem pos (h : RootBox A H D) : 0 < H := by linarith only [h.linear]

theorem disc (h : RootBox A H D) : 0 < H^2+4*A*D := by
  have e := mul_le_mul h.quad h.input (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at e
  linarith only [(abs_le.mp e).1,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h.linear 2]

theorem small (h : RootBox A H D) : |nearRoot A H D| ≤ 4*|D| := by
  have := h.pos
  rw [nearRoot,abs_div,abs_of_pos (by positivity : 0 < H + √(H^2+4*A*D)),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)]
  have bound := h.linear.trans (le_add_of_nonneg_right (sqrt_nonneg (H^2+4*A*D)))
  linarith only [mul_le_mul_of_nonneg_left bound (abs_nonneg D)]

end RootBox

namespace Jet

variable (j : Jet)

def solveU (x₀ x Y : ℝ) :=
  nearRoot (j.m/2) (j.a+j.n*Y) (x-x₀-j.c*Y-j.o*Y^2/2)

def solveY (u v : ℝ) :=
  nearRoot (j.n/2) (j.a+j.m*u) (v-j.b*u-j.l*u^2/2)

theorem solveU_longitude {x₀ u Y : ℝ} (base : 0 < j.A 0 Y) (pos : 0 < j.A u Y) :
    j.solveU x₀ (j.longitude x₀ u Y) Y = u := by
  apply nearRoot_unique
  · simpa [Jet.A,da] using base
  · exact pos.trans_eq (by unfold Jet.A da; ring)
  · unfold longitude
    ring

theorem solveY_ordinate {u Y : ℝ} (base : 0 < j.A u 0) (pos : 0 < j.A u Y) :
    j.solveY u (j.ordinate u Y) = Y := by
  apply nearRoot_unique
  · simpa [Jet.A,da] using base
  · exact pos.trans_eq (by unfold Jet.A da; ring)
  · unfold ordinate
    ring

variable {j} {r x₀ x Y v : ℝ}

theorem Range.mixed_box (h : j.Range) (hu : |u| ≤ 1/10000) (hy : |Y| ≤ 1/10000) :
    0 < j.P Y ∧ 1/2 ≤ j.A u Y ∧ |j.A u Y| ≤ 6 ∧
      |j.B u Y| ≤ 1 ∧ |j.C u Y| ≤ 6 := by
  have e := h.shifted (x := 10000*u) (y := 10000*Y)
    (by rw [abs_mul]; norm_num; linarith only [hu])
    (by rw [abs_mul]; norm_num; linarith only [hy])
    (by norm_num : |(1:ℝ)/10000| ≤ 1/10000)
  rw [show 1/10000*(10000*u) = u by ring, show 1/10000*(10000*Y) = Y by ring] at e
  exact e

theorem Range.mixed_pos (h : j.Range) (hu : |u| ≤ 1/10000) (hy : |Y| ≤ 1/10000) :
    0 < j.A u Y := by linarith only [(h.mixed_box hu hy).2.1]

theorem Range.uniqueU (h : j.Range) (hu : |u| ≤ 1/10000) (hy : |Y| ≤ 1/10000)
    (eq : j.longitude x₀ u Y = x) : j.solveU x₀ x Y = u := by
  rw [← eq]
  exact j.solveU_longitude (h.mixed_pos (by norm_num) hy) (h.mixed_pos hu hy)

theorem Range.uniqueY (h : j.Range) (hu : |u| ≤ 1/10000) (hy : |Y| ≤ 1/10000)
    (eq : j.ordinate u Y = v) : j.solveY u v = Y := by
  rw [← eq]
  exact j.solveY_ordinate (h.mixed_pos hu (by norm_num)) (h.mixed_pos hu hy)

theorem Range.jet_bounds (h : j.Range) :
    |j.l| ≤ 600 ∧ |j.m| ≤ 600 ∧ |j.n| ≤ 600 ∧ |j.o| ≤ 600 := by
  obtain ⟨hm,hl,hn⟩ := h.coefficients (by norm_num : |(1:ℝ)| ≤ 1)
    (by norm_num : |(0:ℝ)| ≤ 1)
  have ho := (h.coefficients (by norm_num : |(0:ℝ)| ≤ 1)
    (by norm_num : |(1:ℝ)| ≤ 1)).2.2
  simp [da,db,dc] at hl hm hn ho
  exact ⟨hl,hm,hn,ho⟩

private theorem root_data {a b c d e X t : ℝ}
    (ha : 1 ≤ a) (hb : |b| ≤ 5) (hc : |c| ≤ 600)
    (hd : |d| ≤ 600) (he : |e| ≤ 600) (hX : |X| ≤ r) (ht : |t| ≤ r)
    (hr : r ≤ 1/1000000) :
    RootBox (c/2) (a+d*t) (X-b*t-e*t^2/2) ∧ |X-b*t-e*t^2/2| ≤ 7*r := by
  have rn := (abs_nonneg _).trans ht
  have lo : 1/2 ≤ a+d*t := by
    have lim := mul_le_mul hd (ht.trans hr) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at lim
    linarith only [ha,(abs_le.mp lim).1]
  have small : |X-b*t-e*t^2/2| ≤ 7*r := by
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (add_le_add (add_le_add hX (mul_le_mul hb ht (abs_nonneg _) (by norm_num)))
      (div_le_div_of_nonneg_right (mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) ht 2)
        (sq_nonneg _) (by norm_num)) (by norm_num))).trans ?_
    nlinarith only [rn,mul_le_mul_of_nonneg_left hr rn]
  exact ⟨⟨by rw [abs_div]; norm_num; linarith only [hc],lo,
    by linarith only [small,hr]⟩,small⟩

theorem Range.dataU (h : j.Range) (hx : |x-x₀| ≤ r) (hy : |Y| ≤ r)
    (hr : r ≤ 1/1000000) :
    RootBox (j.m/2) (j.a+j.n*Y) (x-x₀-j.c*Y-j.o*Y^2/2) ∧
    |x-x₀-j.c*Y-j.o*Y^2/2| ≤ 7*r := by
  obtain ⟨_,hm,hn,ho⟩ := h.jet_bounds
  exact root_data h.a h.bounds.2.2.2 hm hn ho hx hy hr

theorem Range.dataY (h : j.Range) (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hr : r ≤ 1/1000000) :
    RootBox (j.n/2) (j.a+j.m*u) (v-j.b*u-j.l*u^2/2) ∧
    |v-j.b*u-j.l*u^2/2| ≤ 7*r := by
  obtain ⟨hl,hm,hn,_⟩ := h.jet_bounds
  exact root_data h.a (h.b.trans (by norm_num)) hn hm hl hv hu hr

theorem Range.solveU (h : j.Range) (hx : |x-x₀| ≤ r) (hy : |Y| ≤ r)
    (hr : r ≤ 1/1000000) :
    j.longitude x₀ (j.solveU x₀ x Y) Y = x ∧ |j.solveU x₀ x Y| ≤ 28*r := by
  obtain ⟨dom,bound⟩ := h.dataU hx hy hr
  constructor
  · have eq := nearRoot_eq dom.pos dom.disc
    unfold longitude Jet.solveU
    linarith only [eq]
  · unfold Jet.solveU
    linarith only [dom.small,bound]

theorem Range.solveY (h : j.Range) (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hr : r ≤ 1/1000000) :
    j.ordinate u (j.solveY u v) = v ∧ |j.solveY u v| ≤ 28*r := by
  obtain ⟨dom,bound⟩ := h.dataY hu hv hr
  constructor
  · have eq := nearRoot_eq dom.pos dom.disc
    unfold ordinate Jet.solveY
    linarith only [eq]
  · unfold Jet.solveY
    linarith only [dom.small,bound]

def forward (j : Jet) (x₀ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (j.solveU x₀ x.1 x.2, j.ordinate (j.solveU x₀ x.1 x.2) x.2)

def backward (j : Jet) (x₀ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (j.longitude x₀ z.1 (j.solveY z.1 z.2), j.solveY z.1 z.2)

/-- The second physical coordinate is the height offset from the leaf center. -/
theorem Range.backward_forward (h : j.Range) (hx : |x-x₀| ≤ r) (hy : |Y| ≤ r)
    (hr : r ≤ 1/1000000) :
    j.backward x₀ (j.forward x₀ (x,Y)) = (x,Y) := by
  obtain ⟨eq,small⟩ := h.solveU hx hy hr
  have inv := h.uniqueY (by linarith only [small,hr] : |j.solveU x₀ x Y| ≤ 1/10000)
    (by linarith only [hy,hr] : |Y| ≤ 1/10000) rfl
  simp only [backward,forward,inv,eq]

theorem Range.forward_backward (h : j.Range) (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hr : r ≤ 1/1000000) (x₀ : ℝ) :
    j.forward x₀ (j.backward x₀ (u,v)) = (u,v) := by
  obtain ⟨eq,small⟩ := h.solveY hu hv hr
  have inv := h.uniqueU (x₀ := x₀) (by linarith only [hu,hr] : |u| ≤ 1/10000)
    (by linarith only [small,hr] : |j.solveY u v| ≤ 1/10000) rfl
  simp only [backward,forward,inv,eq]

end Jet
end Thomson.Competitor.Cylinder
