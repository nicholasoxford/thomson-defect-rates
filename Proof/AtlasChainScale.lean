module

public import AtlasBlendPull
public import AtlasCoords
public import AtlasTwoScale

@[expose] public section

/-!
# Local estimates for a smooth chain of changes of translation

Only a single weight is needed at a point where the chain changes.
The norm of the displaced three-coordinate point is the scale at
which the weight derivatives and the primitive difference cancel.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Filter Topology
open scoped ContDiff

variable {F G : Grid → ℝ} {V : Grid → Grid} {p : Grid}
    {A B D h w W r γ : ℝ}

theorem TwoScale.add (f : TwoScale F p A h w r) (g : TwoScale G p B h w r) :
    TwoScale (F+G) p (A+B) h w r := by
  refine ⟨f.smooth.add g.smooth,?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add f.value g.value).trans_eq (by ring))
  intro i lo hi
  have a : ContDiffAt ℝ i F p := f.smooth.contDiffAt.of_le (by exact_mod_cast hi)
  have b : ContDiffAt ℝ i G p := g.smooth.contDiffAt.of_le (by exact_mod_cast hi)
  rw [iteratedFDeriv_add_apply a b]
  exact (norm_add_le _ _).trans
    ((add_le_add (f.bound _ lo hi) (g.bound _ lo hi)).trans_eq (by ring))

theorem TwoScale.resize (f : TwoScale F p A h w r)
    (hh : 0 ≤ h) (hr : 0 < r) (cost : A ≤ B) (width : A*w ≤ B*W) :
    TwoScale F p B h W r := by
  refine ⟨f.smooth,f.value.trans ?_,fun i lo hi => (f.bound _ lo hi).trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right width hh]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost hh) hr.le) (by positivity)

theorem TwoScale.enlarge (f : TwoScale F p A h w r)
    (hh : 0 ≤ h) (hw : 0 ≤ w) (hr : 0 < r) (cost : A ≤ B) :
    TwoScale F p B h w r :=
  f.resize hh hr cost (mul_le_mul_of_nonneg_right cost hw)

theorem TwoScale.transfer (f : TwoScale F p A h w r)
    (sm : ContDiff ℝ 3 G) (eq : G =ᶠ[𝓝 p] F) : TwoScale G p A h w r := by
  refine ⟨sm,by rw [eq.eq_of_nhds]; exact f.value,?_⟩
  intro i lo hi
  rw [(eq.iteratedFDeriv ℝ i).eq_of_nhds]
  exact f.bound i lo hi

theorem TwoScale.zero_near (sm : ContDiff ℝ 3 F) (eq : F =ᶠ[𝓝 p] fun _ => 0)
    (ha : 0 ≤ A) (hh : 0 ≤ h) (hw : 0 ≤ w) (hr : 0 < r) :
    TwoScale F p A h w r := by
  refine ⟨sm,?_,?_⟩
  · rw [eq.eq_of_nhds,abs_zero]
    positivity
  intro i lo _
  rw [(eq.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_const_of_ne
    (Nat.one_le_iff_ne_zero.mp lo),Pi.zero_apply,norm_zero]
  positivity

def tipRadius (a γ : ℝ) (z : Grid) := ‖(z.1-a,z.2,γ)‖

theorem tip_lower (a γ : ℝ) (z : Grid) : γ ≤ tipRadius a γ z := by
  rw [tipRadius,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem tip_upper {z : Grid} {a : ℝ} (hg : 0 < γ) (small : γ ≤ w/4)
    (normal : |z.2| ≤ w/4) (near : |z.1-a| < w/4) :
    tipRadius a γ z ≤ w/4 := by
  simp only [tipRadius,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hg]
  exact max_le near.le (max_le normal small)

theorem weight_smooth (hV : ContDiff ℝ 3 V) (hg : 0 < γ) (a : ℝ) :
    ContDiff ℝ 3 (fun z => weight a γ (V z)) := by
  let f := fun z => ((V z).1-a,(V z).2,γ)
  have hc : ContDiff ℝ 3 f :=
    (hV.fst.sub contDiff_const).prodMk (hV.snd.prodMk contDiff_const)
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  have nz : f z ≠ (0 : Space) := fun eq =>
    hg.ne' (congrArg (fun t : Space => t.2.2) eq)
  exact (smooth nz 3).comp z hc.contDiffAt

theorem weight_control (D : ℝ) (hD : 1 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ {a γ : ℝ} {V : Grid → Grid} {p : Grid},
      CoordBounds V p D → 0 < γ → tipRadius a γ (V p) ≤ 1 →
      Control (fun z => weight a γ (V z)) p B (tipRadius a γ (V p)) := by
  obtain ⟨C,hC,outer⟩ := bound_three
  have d := zero_lt_one.trans_le hD
  refine ⟨6*C*D^3,by positivity,?_⟩
  intro a γ V p hv hg rs
  have pos := hg.trans_le (tip_lower a γ (V p))
  have avoid (z : Grid) : ((V z).1-a,(V z).2,γ) ≠ (0:Space) := fun eq =>
    hg.ne' (congrArg (fun t : Space => t.2.2) eq)
  refine ⟨weight_smooth hv.smooth hg _,fun k hk => ?_⟩
  refine (scaled_chain (hv.tip_smooth a γ) avoid pos rs le_rfl
    (hv.tip_bound a γ) outer k hk).trans ?_
  have fac : (k.factorial:ℝ) ≤ 6 := by
    have le : k.factorial ≤ 6 := Nat.factorial_le hk
    exact_mod_cast le
  rw [div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right fac hC.le) (pow_le_pow_right₀ hD hk)
    (by positivity) (by positivity)) (by positivity)

theorem chain_smooth {H : ℕ → Grid → ℝ} (hV : ContDiff ℝ 3 V) (hg : 0 < γ)
    (sm : ∀ j, ContDiff ℝ 3 (H j)) (N : ℕ) (a : ℕ → ℝ) :
    ContDiff ℝ 3 (chain N a γ V H) := by
  induction N with
  | zero =>
    have e : chain 0 a γ V H = H 0 := by funext z; simp [chain,telescope]
    rw [e]
    exact sm _
  | succ n ih =>
    have e : chain (n+1) a γ V H = fun z =>
        chain n a γ V H z + weight (a n) γ (V z) * (H (n+1) z-H n z) := by
      funext z
      exact telescope_step _ _ _
    rw [e]
    exact ih.add ((weight_smooth hV hg _).mul ((sm _).sub (sm _)))

/-- Convert the 2w-wide strip envelope into a w-scale value estimate.
All derivative orders are compared at r. -/
theorem base_estimate (hf : Control F p (commonCost*h*(2*w)) (2*w))
    (hh : 0 ≤ h) (hr : 0 < r) (le : r ≤ w) :
    TwoScale F p (2*commonCost) h w r := by
  have hw := hr.trans_le le
  have hc := commonCost_pos
  exact (hf.toTwoScale hr (by linarith only [le,hw]) hc.le hh).resize hh hr
    (by linarith only [hc]) (by ring_nf; exact le_rfl)

/-- Only the difference of consecutive primitives is multiplied by the
tip weight. Its smaller value bound pays the highest derivative cost. -/
theorem transition_estimate {G F T : Grid → ℝ} {R : ℝ}
    (f : Control F p (commonCost*h*(2*w)) (2*w))
    (g : Control G p (commonCost*h*(2*w)) (2*w))
    (weight : Control T p B R) (gap : |G p-F p| ≤ 2*commonCost*h*R)
    (hh : 0 ≤ h) (hb : 0 ≤ B) (hr : 0 < r) (small : r ≤ R) (le : R ≤ w) :
    TwoScale (F + T * (G-F)) p (2*commonCost + 16*B*commonCost) h w r := by
  have hR := hr.trans_le small
  have hw := hR.trans_le le
  have hc := commonCost_pos
  have diff := g.difference f hR (by linarith only [hw,le]) hc.le hh gap
  have weighted : Control (T * (G-F)) p ((16*B*commonCost)*h*R) R := by
    rw [show 16*B*commonCost*h*R = 8*B*(2*commonCost*h*R) by ring]
    exact weight.mul diff hR hb (by positivity)
  have term := weighted.toTwoScale hr small (by positivity) hh
  exact (base_estimate f hh hr (small.trans le)).add
    (term.resize hh hr le_rfl (mul_le_mul_of_nonneg_left le (by positivity)))

end Thomson.Competitor.Cylinder.Blend

