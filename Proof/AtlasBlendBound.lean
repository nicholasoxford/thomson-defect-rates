module

public import AtlasBlend
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Transport the homogeneous cutoff to the mixed coordinates

Rescale the output of the unmodified chart by the reciprocal of the
local distance before using the higher chain rule. Homogeneity permits
this point-dependent constant to be chosen separately at each point.
-/
noncomputable section
namespace Thomson.Competitor.Cylinder.Blend
open Real Filter Topology Set
open scoped ContDiff

theorem bound_three :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ 3 → ∀ y : Space, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k step y‖ ≤ C := by
  obtain ⟨A,a,ha⟩ := uniform 0
  obtain ⟨B,b,hb⟩ := uniform 1
  obtain ⟨C,c,hc⟩ := uniform 2
  obtain ⟨D,d,hd⟩ := uniform 3
  refine ⟨A+B+C+D,by positivity,?_⟩
  intro k hk y hy
  have ne : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hy)
  have aux (j : ℕ) (M : ℝ) (hm : 0 ≤ M) : M/‖y‖^j ≤ M :=
    div_le_self hm (one_le_pow₀ hy)
  interval_cases k
  · exact (ha y ne).trans ((aux 0 A a.le).trans (by linarith only [b,c,d]))
  · exact (hb y ne).trans ((aux 1 B b.le).trans (by linarith only [a,c,d]))
  · exact (hc y ne).trans ((aux 2 C c.le).trans (by linarith only [a,b,d]))
  · exact (hd y ne).trans ((aux 3 D d.le).trans (by linarith only [a,b,c]))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → Space} {r D : ℝ} {x : E}

theorem scaled_chain (hf : ContDiff ℝ 3 f) (avoid : ∀ z, f z ≠ 0)
    (hr : 0 < r) (rs : r ≤ 1) (dist : r ≤ ‖f x‖)
    (bound : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i)
    {C : ℝ} (outer : ∀ k : ℕ, k ≤ 3 → ∀ y : Space, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k step y‖ ≤ C) (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (step ∘ f) x‖ ≤ (k.factorial:ℝ)*C*(D/r)^k := by
  let g : E → Space := r⁻¹ • f
  let s : Set Space := {0}ᶜ
  have go : ContDiff ℝ 3 g := hf.const_smul r⁻¹
  have nz (z : E) : g z ∈ s := smul_ne_zero (inv_ne_zero hr.ne') (avoid z)
  have so : IsOpen s := isClosed_singleton.isOpen_compl
  have sc : ContDiffOn ℝ 3 step s := fun y hy =>
    (smooth (show y ≠ 0 from hy) 3).contDiffWithinAt
  have eq : step ∘ f = step ∘ g := funext fun z => (scale _ (inv_pos.mpr hr) (f z)).symm
  have gy : 1 ≤ ‖g x‖ := by
    rw [show g x = r⁻¹ • f x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (le_inv_mul_iff₀ hr).mpr (by simpa only [mul_one] using dist)
  rw [eq]
  refine norm_iteratedFDeriv_comp_le' (range_subset_iff.mpr nz) so.uniqueDiffOn sc go
    (by exact_mod_cast hk) x ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i so (nz x)]
    exact outer i (hi.trans hk) _ gy
  · intro i lo hi
    have hc : ContDiffAt ℝ i f x := hf.contDiffAt.of_le (by exact_mod_cast hi.trans hk)
    rw [show g = r⁻¹ • f from rfl,iteratedFDeriv_const_smul_apply hc,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_pow,inv_mul_eq_div]
    exact div_le_div₀
      ((norm_nonneg _).trans (bound i lo (hi.trans hk))) (bound i lo (hi.trans hk)) (pow_pos hr _)
      (pow_le_of_le_one hr.le rs (Nat.one_le_iff_ne_zero.mp lo))

end Thomson.Competitor.Cylinder.Blend

